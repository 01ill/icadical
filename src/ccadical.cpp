// #define NDEBUG
#include <cstddef>
#include <cstdint>
#include <string>
#include <random>
#include <fstream>
#include <unordered_map>
#include <vector>
#include <cassert>
#include <algorithm>
#include <memory>

#include "common.hpp"
#include "cadical/cadical.hpp"
#include "cadical/resources.hpp"
#include "cadical/terminal.hpp"
#include "cadical/util.hpp"

struct Options {
    iCadicalOption<int> quiet{"quiet",
                              "do not print messages from the workers", 0};
    iCadicalOption<int> verbosity{"verbosity", "sets the verbose level", 0};
    iCadicalOption<std::string> cnfPath{"<input.cnf>", "path of the input cnf file",
                                          "stdin"};
    iCadicalOption<std::string> icnfPath{"<output.icnf>",
                                         "path of the output icnf file", "stdout"};
    iCadicalOption<int> noLookahead{"no-lookahead", "dont use lookahead to weigh found variables", 0};
    iCadicalOption<int> lookaheadK{"lookahead-k", "count of lookahead variables", 40};
    iCadicalOption<int> depth{"depth", "specify maximum amount of split variables, i.e. cube length", 10};
    iCadicalOption<int> lsDepth{"ls-depth", "specify maximum depth of local search", 2};
    iCadicalOption<int> cutoffPct{"cutoff-pct", "cutoff branch after xx% variables have already been implied after propagate", 70};
    iCadicalOption<int> rounds{"rounds", "rounds of local search", 25};
    std::vector<iCadicalOption<std::string> *> stringOptions;
    std::vector<iCadicalOption<int> *> intOptions;
    // also pass explicitly given options to CaDiCaL
    std::vector<std::string> cadicalOptions;
    // cadical can also take default configuration
    std::vector<std::string> cadicalConfigurations;

    Options() {
        stringOptions = {&icnfPath, &cnfPath};
        intOptions = {
            &verbosity,  &quiet, &depth, &rounds, &lsDepth, &cutoffPct, &noLookahead, &lookaheadK,
        };
    }
};
static Options options;
static Logger logger;

static void printUsage() {
    std::printf(
        "usage: ccadical [ <option> ...] <input.cnf> <output.icnf>\n"
        "\n"
        "where you can pass the following paths:\n");
    for (auto option : options.stringOptions) {
        std::printf("  %-27s%-60s [%s]\n", option->name, option->description,
                    option->def.c_str());
    }
    std::printf("\nwhere '<option>' is one of the following options:\n");
    for (auto option : options.intOptions) {
        std::printf("  --%-25s%-60s [%d]\n", option->name, option->description,
                    option->def);
    }

    std::printf("\nall other <options> are passed to CaDiCaL\n");
}

struct Score {
    double base;
    double flips;
    double broken;
    double weight;
    int la;

    Score() {
        base = 0.1;
        flips = base;
        broken = base;
        weight = base;
        la = 0;
    }

    Score(double base) : base(base), flips(base), broken(base), weight(base), la(0) { }

    void set_flip_score(int flips, int max_flips) {
        this->flips = std::max(base, static_cast<double>(flips) / static_cast<double>(max_flips));
    };

    void set_broken_score(int broken, int max_broken) {
        this->broken = std::max(base, static_cast<double>(broken) / static_cast<double>(max_broken));
    };

    void set_weight_score(double weight, double max_weight) {
        this->weight = std::max(base, weight / max_weight);
    };

    void set_la_score(int score) {
        this->la = score;
    }

    double score() {
        return flips * broken * weight;
    }
};

// for now a small helper to generate the cubes
// later on might be helpful for concurrent lookahead/solving
struct TreeNode {
    int parent = -1;
    int left{-1}; // left = assign true
    int right{-1}; // right = assign false
    // the assumptions +- are given to the children
    // the root does lookahead but cant make +-. so zero
    int lit = 0;
};

struct DecisionTree {
    std::vector<TreeNode> nodes;

    DecisionTree() {
        nodes.emplace_back();
    }

    std::vector<int> val_walk(int node_idx) {
        std::vector<int> chain{};
        TreeNode node = nodes[node_idx];
        while (node.parent != 0) {
            chain.push_back(node.lit);
            node = nodes[node.parent];
        }
        return chain;
    }

    void print_tree() {
        for (int i = 0; i < static_cast<int>(this->nodes.size()); i++) {
            logger.msg(1, "node %d: lit: %d, parent: %d, left: %d, right: %d", i, this->nodes[i].lit, this->nodes[i].parent, this->nodes[i].left, this->nodes[i].right);
        }
    }
};


static int build_decision_tree_dynamic(CaDiCaL::Solver * solver, std::vector<std::vector<int>> &cubes, int max_depth = 10, float rand_factor = 0.5) {
    std::random_device rd;
    std::mt19937 gen(rd());
    std::uniform_real_distribution<> distr(0, 1);
    std::vector<int> assumptions{};
    DecisionTree dt = DecisionTree();
    int depth = 0;
    int node_idx = 0;
    bool backtrack = false;
    // cant get any longer
    std::vector<int> chain(max_depth, 0);
    while (true) {
        TreeNode parent_node = dt.nodes[node_idx];
        if (backtrack) {
            logger.msg(1, "backtrack at depth %d", depth);
            logger.msg(1, "node: lit: %d, parent: %d, left: %d, right: %d", parent_node.lit, parent_node.parent, parent_node.left, parent_node.right);

            // we've hit a stop so we must reset all assumptions
            // (cadical provides no granular control over assumptions)
            solver->reset_assumptions();
            // leaf nodes also have -1 in their childs so backtrack at least once
            do {
                depth--;
                node_idx = dt.nodes[node_idx].parent;

            } while (dt.nodes[node_idx].right != -1 && node_idx != 0);
            parent_node = dt.nodes[node_idx];
            logger.msg(1, "backtrack finished at depth %d. backtracked to:", depth);
            logger.msg(1, "node: lit: %d, parent: %d, left: %d, right: %d", parent_node.lit, parent_node.parent, parent_node.left, parent_node.right);
            backtrack = false;

            if (node_idx == 0 && parent_node.right != -1 && parent_node.left != -1) {
                break;
            }
        }

        // reached max depth: set cutoff leaf and backtrack
        // max_depth "=" levels, i.e. stops after depth -1
        if (depth >= max_depth) {
            logger.msg_nonl(1, "reached max depth %d. GENERATED CUBE: ", depth);
            assumptions.clear();
            for (int i = 0; i < depth; i++) {
                logger.msg_plain(1, "%d ", chain[i]);
                assumptions.push_back(chain[i]);
            }
            cubes.push_back(assumptions);
            logger.msg(1, "");
            backtrack = true;
            continue;
        }

        // we dont have any child nodes so create new ones and
        if (parent_node.left == -1) {
            int splitter = solver->lookahead();
            logger.msg(1, "lookahead: %d", splitter);

            // splitter solved the formula: might be SAT, UNSAT or inconclusive when empty formula
            // if SAT we can end it all
            // if UNSAT we can refute the leaf
            // else ??? (for now assert that it doesnt happen ...)
            if (splitter == 0) {
                if (solver->state() == CaDiCaL::State::SATISFIED) {
                    return CaDiCaL::Status::SATISFIABLE;
                } else if (solver->state() == CaDiCaL::State::UNSATISFIED) {
                    depth = 0;
                    node_idx = 0;
                    backtrack = true;
                    continue;
                }
                assert(solver->state() != CaDiCaL::State::INCONCLUSIVE);
            }

            TreeNode left = TreeNode();
            left.parent = node_idx;
            left.lit = splitter;
            dt.nodes.emplace_back(left);
            dt.nodes[node_idx].left = static_cast<int>(dt.nodes.size() - 1);
            node_idx = static_cast<int>(dt.nodes.size() - 1);

            for (int i = 0; i < depth; i++) {
                solver->assume(chain[i]);
            }
            solver->assume(splitter);
            logger.msg(1, "assuming %d at depth %d", splitter, depth);
            chain[depth] = splitter;
        } else if (parent_node.right == -1) {
            int value = dt.nodes[parent_node.left].lit;
            TreeNode right = TreeNode();
            right.parent = node_idx;
            right.lit = -value;
            dt.nodes.emplace_back(right);
            dt.nodes[node_idx].right = static_cast<int>(dt.nodes.size() - 1);
            node_idx = static_cast<int>(dt.nodes.size() - 1);

            for (int i = 0; i < depth; i++) {
                solver->assume(chain[i]);
            }
            solver->assume(-value);
            logger.msg(1, "assuming %d at depth %d", -value, depth);
            chain[depth] = -value;
        }
        depth++;
    }
    logger.msg(1, "finished building decision tree");
    dt.print_tree();
    return 0;
}

static bool write_icnf(const char *in_path, const char *out_path, const std::vector<std::vector<int>> &cubes) {
    std::ifstream in(in_path);
    std::ofstream out(out_path);

    if (!in || !out) return false;

    std::string line;
    // copy the file and rewrite the header
    while (std::getline(in, line)) {
        if (line.rfind("p cnf", 0) == 0) {
            out << "p inccnf\n";
        } else {
            out << line << "\n";
        }
    }

    for (const auto & cube : cubes) {
        out << 'a';
        for (int lit : cube) {
            if (lit) out << ' ' << lit;
        }
        out << " 0\n";
    }
    return static_cast<bool>(out);
}

static int static_tree(const std::vector<int> & values, std::vector<std::vector<int>> & cubes) {
    int depth = static_cast<int>(values.size());
    std::vector<int> assumptions{};
    DecisionTree dt = DecisionTree();
    int node_idx = 0;
    int current_depth = 0;
    bool backtrack = false;
    // cant get any longer
    std::vector<int> chain(depth, 0);
    while (true) {
        TreeNode parent_node = dt.nodes[node_idx];
        if (backtrack) {
            logger.msg(1, "backtrack at depth %d", current_depth);
            logger.msg(1, "node: lit: %d, parent: %d, left: %d, right: %d",
                        parent_node.lit, parent_node.parent, parent_node.left,
                        parent_node.right);

            // leaf nodes also have -1 in their childs so backtrack at least
            // once
            do {
                current_depth--;
                node_idx = dt.nodes[node_idx].parent;

            } while (dt.nodes[node_idx].right != -1 && node_idx != 0);
            parent_node = dt.nodes[node_idx];
            logger.msg(1, "backtrack finished at depth %d. backtracked to:",
                        current_depth);
            logger.msg(1, "node: lit: %d, parent: %d, left: %d, right: %d",
                        parent_node.lit, parent_node.parent, parent_node.left,
                        parent_node.right);
            backtrack = false;

            if (node_idx == 0 && parent_node.right != -1 &&
                parent_node.left != -1) {
                break;
            }
        }

        // reached max depth: set cutoff leaf and backtrack
        // max_depth "=" levels, i.e. stops after depth -1
        if (current_depth >= depth) {
            logger.msg_nonl(1, "reached max depth %d. GENERATED CUBE: ",
                        current_depth);
            assumptions.clear();
            for (int i = 0; i < current_depth; i++) {
                logger.msg_plain(1, "%d ", chain[i]);
                assumptions.push_back(chain[i]);
            }
            cubes.push_back(assumptions);
            logger.msg(1, "");
            backtrack = true;
            continue;
        }

        // we dont have any child nodes so create new ones and
        if (parent_node.left == -1) {
            int splitter = values[current_depth];
            logger.msg(1, "lookahead: %d", splitter);

            TreeNode left = TreeNode();
            left.parent = node_idx;
            left.lit = splitter;
            dt.nodes.emplace_back(left);
            dt.nodes[node_idx].left = static_cast<int>(dt.nodes.size() - 1);
            node_idx = static_cast<int>(dt.nodes.size() - 1);
            chain[current_depth] = splitter;
            logger.msg(1, "assuming %d at depth %d", splitter, current_depth);
        } else if (parent_node.right == -1) {
            int value = dt.nodes[parent_node.left].lit;
            TreeNode right = TreeNode();
            right.parent = node_idx;
            right.lit = -value;
            dt.nodes.emplace_back(right);
            dt.nodes[node_idx].right = static_cast<int>(dt.nodes.size() - 1);
            node_idx = static_cast<int>(dt.nodes.size() - 1);
            chain[current_depth] = -value;
            logger.msg(1, "assuming %d at depth %d", -value, current_depth);
        }
        current_depth++;
    }
    logger.msg(1, "finished building decision tree");
    dt.print_tree();
    return 0;
}

static int localsearch_test(CaDiCaL::Solver * solver, int depth, int rounds) {
    solver->limit("localsearch", rounds);
    solver->limit("conflicts", 0);
    int res = solver->solve();
    std::printf("RESULT ROUND 1: %d\n", res);
    std::vector<std::pair<int, int>> most_flips = solver->localsearch_most_flipped_with_counts(depth);
    for (auto flip : most_flips) {
        std::printf("var: %d, count: %d\n", flip.first, flip.second);
    }
    solver->assume(most_flips[0].first);
    res = solver->propagate();
    std::printf("PROPAGATE ROUND 1: %d\n", res);
    std::vector<int> implicates;
    solver->implied(implicates);
    for (auto lit : implicates) {
        std::printf("%d\n", lit);
    }
    solver->limit("localsearch", rounds);
    solver->limit("conflicts", 0);
    solver->assume(most_flips[0].first);
    res = solver->solve();
    std::printf("RESULT ROUND 2: %d\n", res);
    most_flips = solver->localsearch_most_flipped_with_counts(depth);
    for (auto flip : most_flips) {
        std::printf("var: %d, count: %d\n", flip.first, flip.second);
    }
    // std::vector<std::pair<int, int>> broken = solver->localsearch_most_broken_with_counts(depth);
    // for (auto flip : broken) {
    //     std::printf("var: %d, count: %d\n", flip.first, flip.second);
    // }

    std::printf("\n");
    return 0;
}

static int localsearch_test_weights(CaDiCaL::Solver * solver, int depth, int rounds) {
    solver->limit("localsearch", rounds);
    solver->limit("conflicts", 0);
    int res = solver->solve();
    std::printf("RESULT ROUND 1: %d\n", res);
    std::vector<std::pair<int, double>> most_flips = solver->localsearch_weights(depth);
    for (auto flip : most_flips) {
        std::printf("var: %d, count: %d\n", flip.first, flip.second);
    }
    solver->assume(most_flips[0].first);
    res = solver->propagate();
    std::printf("PROPAGATE ROUND 1: %d\n", res);
    std::vector<int> implicates;
    solver->implied(implicates);
    for (auto lit : implicates) {
        std::printf("%d\n", lit);
    }
    solver->limit("localsearch", rounds);
    solver->limit("conflicts", 0);
    solver->assume(most_flips[0].first);
    res = solver->solve();
    std::printf("RESULT ROUND 2: %d\n", res);
    most_flips = solver->localsearch_weights(depth);
    for (auto flip : most_flips) {
        std::printf("var: %d, count: %d\n", flip.first, flip.second);
    }
    // std::vector<std::pair<int, int>> broken = solver->localsearch_most_broken_with_counts(depth);
    // for (auto flip : broken) {
    //     std::printf("var: %d, count: %d\n", flip.first, flip.second);
    // }

    std::printf("\n");
    return 0;
}

static int localsearch_test_broken(CaDiCaL::Solver * solver, int depth, int rounds) {
    solver->limit("localsearch", rounds);
    solver->limit("conflicts", 0);
    int res = solver->solve();
    std::printf("RESULT ROUND 1: %d\n", res);
    std::vector<std::pair<int, int>> most_flips = solver->localsearch_most_broken_with_counts(depth);
    for (auto flip : most_flips) {
        std::printf("var: %d, count: %d\n", flip.first, flip.second);
    }
    solver->assume(most_flips[0].first);
    res = solver->propagate();
    std::printf("PROPAGATE ROUND 1: %d\n", res);
    std::vector<int> implicates;
    solver->implied(implicates);
    for (auto lit : implicates) {
        std::printf("%d\n", lit);
    }
    solver->limit("localsearch", rounds);
    solver->limit("conflicts", 0);
    solver->assume(most_flips[0].first);
    res = solver->solve();
    std::printf("RESULT ROUND 2: %d\n", res);
    std::vector<std::pair<int, double>> weights = solver->localsearch_weights(depth);
    for (auto flip : weights) {
        std::printf("var: %d, count: %f\n", flip.first, flip.second);
    }
    // std::vector<std::pair<int, int>> broken = solver->localsearch_most_broken_with_counts(depth);
    // for (auto flip : broken) {
    //     std::printf("var: %d, count: %d\n", flip.first, flip.second);
    // }

    std::printf("\n");
    return 0;
}

static void localsearch_with_propagate(CaDiCaL::Solver * solver, int depth, int rounds, std::vector<int> &values) {
    std::vector<int> propagates;
    std::vector<int> ls_values;
    propagates.assign(solver->vars() + 1, 0);
    for (int i = 0; i < depth; i++) {
        solver->limit("localsearch", rounds);
        solver->limit("conflicts", 0);
        solver->reset_assumptions();
        for (auto lit : ls_values) {
            solver->assume(lit);
        }
        int res = solver->solve();
        std::printf("RESULT ROUND %d: %d\n", i, res);
        std::vector<std::pair<int, int>> most_flips = solver->localsearch_most_flipped_with_counts(100);
        for (int j = 0; j < 10; j++) {
            std::printf("found: %d\n" ,most_flips[j].first);
        }
        int new_lit = most_flips[0].first;
        for (const auto & flip : most_flips) {
            if (propagates[std::abs(flip.first)]) {
                std::printf("%d in propagates. skipping.\n", flip.first);
                continue;
            } else {
                new_lit = flip.first;
                std::printf("%d not implied. setting.\n", flip.first);
                break;
            }
        }
        ls_values.push_back(new_lit);
        for (auto lit : ls_values) {
            solver->assume(lit);
        }
        res = solver->propagate();
        if (res == 20) {
            break;
        }
        std::printf("RESULT PROPAGATE %d: %d\n", i, res);
        std::vector<int> implicates;
        solver->implied(implicates);
        std::sort(implicates.begin(), implicates.end(), [](int a, int b) {
            return abs(a) < abs(b);
        });
        std::printf("implied: %zu\n", implicates.size());
        for (auto lit : implicates) {
            propagates[std::abs(lit)] = 1;
        }
        implicates.clear();
    }
    values = std::move(ls_values);
}

static int localsearch_propagate_recursive(CaDiCaL::Solver * solver, std::vector<int> &current_cube, std::vector<std::vector<int>> &cubes, const std::vector<int> &lit_candidates, int max_cube_depth, int max_ls_depth, int rounds) {

    int depth = static_cast<int>(current_cube.size());

    // in beginning always find the implied variables (or check if we need to stop)
    // solver->reset_assumptions();
    // for (auto lit : current_cube) {
    //     solver->assume(lit);
    // }
    // solver->limit("localsearch", 0);
    // solver->limit("conflicts", 100);
    // int prop_res = solver->solve();

    // if (prop_res == CaDiCaL::Status::SATISFIABLE) {
    //     std::printf("SAT AT DEPTH %d AFTER SOLVE\n", depth);
    //     return CaDiCaL::Status::SATISFIABLE;
    // }
    // // if UNSAT we stop directly to not spend more work
    // if (prop_res == CaDiCaL::Status::UNSATISFIABLE) {
    //     cubes.push_back(current_cube);
    //     std::printf("UNSAT AT DEPTH %d AFTER SOLVE. GENERATED CUBE: ", depth);
    //     for (int i = 0; i < depth; i++) {
    //         std::printf("%d ", current_cube[i]);
    //     }
    //     std::printf("\n");
    //     return 0;
    // }

    std::vector<int> implicates;
    solver->reset_assumptions();
    for (auto lit : current_cube) {
        solver->assume(lit);
    }
    int prop_res = solver->propagate();
    if (prop_res == CaDiCaL::Status::SATISFIABLE) {
        logger.msg(1,"SAT AT DEPTH %d AFTER PROP", depth);
        return CaDiCaL::Status::SATISFIABLE;
    }
    // if UNSAT we stop directly to not spend more work
    if (prop_res == CaDiCaL::Status::UNSATISFIABLE) {
        cubes.push_back(current_cube);
        logger.msg_nonl(1, "UNSAT AT DEPTH %d AFTER PROP. GENERATED CUBE: ", depth);
        for (int i = 0; i < depth; i++) {
            logger.msg_plain(1, "%d ", current_cube[i]);
        }
        logger.msg(1, "");
        return 0;
    }

    if (depth >= max_cube_depth) {
        cubes.push_back(current_cube);
        logger.msg_nonl(1, "reached max depth %d. GENERATED CUBE: ", depth);
        for (int i = 0; i < depth; i++) {
            logger.msg_plain(1, "%d ", current_cube[i]);
        }
        logger.msg(1, "");
        return 0;
    }

    solver->implied(implicates);
    int cutoff_vars = static_cast<int>((static_cast<float>(options.cutoffPct.get()) / 100.0f) * static_cast<float>(solver->active()));
    if (static_cast<int>(implicates.size()) >= cutoff_vars) {
        cubes.push_back(current_cube);
        logger.msg_nonl(1, "assigned enough variables after prop. %zu / %d (pct: %.2f, setting: %.2f, depth: %d). GENERATED CUBE: ", implicates.size(), solver->active(), static_cast<float>(implicates.size()) / static_cast<float>(solver->active()), static_cast<float>(options.cutoffPct.get()) / 100.0, depth);
        for (int i = 0; i < depth; i++) {
            logger.msg_plain(1, "%d ", current_cube[i]);
        }
        logger.msg(1, "");
        return 0;

    }

    // std::sort(implicates.begin(), implicates.end(), [](int a, int b) {
    //     return abs(a) < abs(b);
    // });
    std::vector<int> propagates(solver->vars() + 1, 0);
    for (auto lit : implicates) {
        propagates[std::abs(lit)] = 1;
    }

    // Only run localsearch on the upper levels
    std::vector<int> next_flips;
    if (lit_candidates.empty() || depth < max_ls_depth) {
        solver->reset_assumptions();
        for (auto lit : current_cube) {
            solver->assume(lit);
        }
        solver->limit("localsearch", rounds);
        solver->limit("conflicts", 0);
        int ls_res = solver->solve();
        // logger.msg(1, "RESULT ROUND at d %d: %d", depth, ls_res);
        // for (int j = 0; j < 10; j++) {
        //     logger.msg(1, "found: %d" ,most_flips[j].first);
        // }
        if (ls_res == CaDiCaL::Status::SATISFIABLE) {
            logger.msg(1, "SAT AT DEPTH %d AFTER LS", depth);
            return CaDiCaL::Status::SATISFIABLE;
        }
        // if UNSAT we stop directly to not spend more work
        if (ls_res == CaDiCaL::Status::UNSATISFIABLE) {
            cubes.push_back(current_cube);
            logger.msg_nonl(1, "UNSAT AT DEPTH %d AFTER LS. GENERATED CUBE: ", depth);
            for (int i = 0; i < depth; i++) {
                logger.msg_plain(1, "%d ", current_cube[i]);
            }
            logger.msg(1, "");
            return 0;
        }

        std::unordered_map<int, Score> local_scores;
        std::vector<std::pair<int, int>> most_flips = solver->localsearch_most_flipped_with_counts(100);
        if (!most_flips.empty() && most_flips[0].second > 0) {
            int max_flip = most_flips[0].second;
            for (const auto & p : most_flips) {
                local_scores[std::abs(p.first)].set_flip_score(p.second, max_flip);
            }
        }
        std::vector<std::pair<int, int>> most_broken = solver->localsearch_most_broken_with_counts(100);
        if (!most_broken.empty() && most_broken[0].second > 0) {
            int max_broken = most_broken[0].second;
            for (const auto & p : most_broken) {
                local_scores[std::abs(p.first)].set_broken_score(p.second, max_broken);
            }
        }
        std::vector<std::pair<int, double>> weights = solver->localsearch_weights(100);
        if (!weights.empty() && weights[0].second > 0) {
            double max_weight = weights[0].second;
            for (const auto & p : weights) {
                local_scores[std::abs(p.first)].set_weight_score(p.second, max_weight);
            }
        }

        next_flips.reserve(local_scores.size());
        for (const auto & entry : local_scores) {
            next_flips.push_back(entry.first);
        }
        int k = std::min(100, static_cast<int>(next_flips.size()));
        std::partial_sort(next_flips.begin(), next_flips.begin() + k, next_flips.end(), [&](int a, int b) {
            return local_scores[a].score() > local_scores[b].score();
        });
        next_flips.resize(k);
    } else {
        // if we are deeper just carry on with the previously found flips
        next_flips = lit_candidates;
    }

    int splitter = 0;
    bool fallback = options.noLookahead.get();
    if (!options.noLookahead.get()) {
        // lookahead is separate from the localsearch part
        // we take either the newly found variables from localsearch or the older ones from the upper levels
        int start_prop = static_cast<int>(implicates.size());
        std::vector<std::pair<int, int>> scores;
        int checked = 0;
        for (auto lit : next_flips) {
            if (propagates[std::abs(lit)]) {
                continue;
            }
            if (checked >= options.lookaheadK.get()) {
                break;
            }
            checked++;
            implicates.clear();
            solver->reset_assumptions();
            for (auto lit : current_cube) {
                solver->assume(lit);
            }
            solver->assume(lit);
            int la_res_p = solver->propagate();
            if (la_res_p == CaDiCaL::Status::SATISFIABLE) {
                logger.msg(1,"SAT AT DEPTH %d AFTER PROP", depth);
                return CaDiCaL::Status::SATISFIABLE;
            }
            // if UNSAT we stop directly to not spend more work
            if (la_res_p == CaDiCaL::Status::UNSATISFIABLE) {
                continue;
                // cubes.push_back(current_cube);
                // logger.msg_nonl(1, "UNSAT AT DEPTH %d AFTER LA_PROP_POS. GENERATED CUBE: ", depth);
                // for (int i = 0; i < depth; i++) {
                //     logger.msg_plain(1, "%d ", current_cube[i]);
                // }
                // logger.msg(1, "");
                // return 0;
            }

            solver->implied(implicates);
            assert(static_cast<int>(implicates.size()) >= start_prop);
            int diff_p = std::abs(static_cast<int>(implicates.size()) - start_prop);

            implicates.clear();
            solver->reset_assumptions();
            for (auto lit : current_cube) {
                solver->assume(lit);
            }
            solver->assume(-lit);
            int la_res_n = solver->propagate();
            if (la_res_n == CaDiCaL::Status::SATISFIABLE) {
                logger.msg(1,"SAT AT DEPTH %d AFTER PROP", depth);
                return CaDiCaL::Status::SATISFIABLE;
            }
            // if UNSAT we stop directly to not spend more work
            if (la_res_n == CaDiCaL::Status::UNSATISFIABLE) {
                continue;
                // cubes.push_back(current_cube);
                // logger.msg_nonl(1, "UNSAT AT DEPTH %d AFTER LA_PROP_NEG. GENERATED CUBE: ", depth);
                // for (int i = 0; i < depth; i++) {
                //     logger.msg_plain(1, "%d ", current_cube[i]);
                // }
                // logger.msg(1, "");
                // return 0;
            }

            solver->implied(implicates);
            assert(static_cast<int>(implicates.size()) >= start_prop);
            int diff_n = std::abs(static_cast<int>(implicates.size()) - start_prop);

            int score = diff_p * diff_n;
            scores.emplace_back(lit, score);
        }
        if (scores.empty()) {
            fallback = true;
        } else {
            std::sort(scores.begin(), scores.end(), [](const auto &a, const auto &b) {
                return a.second > b.second;
            });
            splitter = scores[0].first;
            next_flips.clear();
            for (size_t i = 1; i < scores.size(); i++) {
                next_flips.push_back(scores[i].first);
            }
        }
    }

    if (fallback) {
        for (auto lit : next_flips) {
            if (!propagates[std::abs(lit)]) {
                splitter = lit;
                break;
            }
        }
    }

    if (!splitter) {
        logger.msg(1, "NO SPLITTER FOUND AT DEPTH %d", depth);
        cubes.push_back(current_cube);
        return 0;
    } else {
        logger.msg(1, "SPLITTER %d FOUND AT DEPTH %d", splitter, depth);
    }

    current_cube.push_back(splitter);
    if (localsearch_propagate_recursive(solver, current_cube, cubes, next_flips, max_cube_depth, max_ls_depth, rounds) == CaDiCaL::Status::SATISFIABLE) {
        logger.msg(1, "SAT AT DEPTH %d with %d", depth, splitter);
        return CaDiCaL::Status::SATISFIABLE;
    }

    current_cube.back() = -splitter;
    if (localsearch_propagate_recursive(solver, current_cube, cubes, next_flips, max_cube_depth, max_ls_depth, rounds) == CaDiCaL::Status::SATISFIABLE) {
        logger.msg(1, "SAT AT DEPTH %d with %d", depth, -splitter);
        return CaDiCaL::Status::SATISFIABLE;
    }

    current_cube.pop_back();
    return 0;
}

int main(int argc, char ** argv) {
    std::unique_ptr<CaDiCaL::Solver> solver(new CaDiCaL::Solver);
    // solver->set_long_option("--verbose=3");
    solver->set_long_option("--quiet=1");
    // solver->set("walkmineffinit", 1e7);
    solver->configure("plain");
    std::vector<std::string> args(argv, argv + argc);
    std::vector<std::string> positionalPaths;
    int _verbosity = 0;
    for (int i = 1; i < static_cast<int>(args.size()); i++) {
        std::string & arg = args[i];
        // like cadical: if no path is supplied we take the stdin
        // TODO: actually take the stdin then
        if (arg[0] != '-' || args.size() == 1) {
            positionalPaths.emplace_back(arg);
            continue;
        }
        if (arg == "-h" || arg == "--help") {
            printUsage();
            return 0;
        } else if (arg == "-v") {
            _verbosity++;
        } else if (arg == "--quiet" || arg == "-q") {
            options.quiet.set(1);
        } else if (arg == "--optimization" || arg == "-O") {
            if (argc <= ++i) {
                logger.error("parse error: optimization needs a number supplied");
                return 1;
            }
            int val;
            if (!CaDiCaL::parse_int_str(args[i].c_str(), val)) {
                logger.error(
                    "parse error: decision-limit needs an int argument "
                    "(supplied: %s)",
                    args[i].c_str());
                return 1;
            }
        } else if (arg == "--depth" ) {
            if (argc <= ++i) {
                logger.error("parse error: depth needs a number supplied");
                return 1;
            }
            int val;
            if (!CaDiCaL::parse_int_str(args[i].c_str(), val)) {
                logger.error("parse error: depth needs an int argument "
                             "(supplied: %s)",
                             args[i].c_str());
                return 1;
            }
            options.depth.set(val);
        } else if (arg == "--lookahead-k" ) {
            if (argc <= ++i) {
                logger.error("parse error: lookahead-k needs a number supplied");
                return 1;
            }
            int val;
            if (!CaDiCaL::parse_int_str(args[i].c_str(), val)) {
                logger.error("parse error: lookahead-k needs an int argument "
                             "(supplied: %s)",
                             args[i].c_str());
                return 1;
            }
            options.lookaheadK.set(val);
        } else if (arg == "--no-lookahead") {
            options.noLookahead.set(1);
        } else if (arg == "--ls-depth" ) {
            if (argc <= ++i) {
                logger.error("parse error: ls-depth needs a number supplied");
                return 1;
            }
            int val;
            if (!CaDiCaL::parse_int_str(args[i].c_str(), val)) {
                logger.error("parse error: ls-depth needs an int argument "
                             "(supplied: %s)",
                             args[i].c_str());
                return 1;
            }
            options.lsDepth.set(val);
        } else if (arg == "--cutoff-pct" ) {
            if (argc <= ++i) {
                logger.error("parse error: cutoff-pct needs a number supplied");
                return 1;
            }
            int val;
            if (!CaDiCaL::parse_int_str(args[i].c_str(), val)) {
                logger.error("parse error: cutoff-pct needs an int argument "
                             "(supplied: %s)",
                             args[i].c_str());
                return 1;
            }
            options.cutoffPct.set(val);
        } else if (arg == "--rounds") {
            if (argc <= ++i) {
                logger.error("parse error: rounds needs a number supplied");
                return 1;
            }
            int val;
            if (!CaDiCaL::parse_int_str(args[i].c_str(), val)) {
                logger.error("parse error: rounds needs an int argument "
                             "(supplied: %s)",
                             args[i].c_str());
                return 1;
            }
            options.rounds.set(val);
        }
        // all options which are unknown are assummed to be passed to
        // cadical
        else {
            if (solver->is_valid_long_option(arg.c_str())) {
                options.cadicalOptions.emplace_back(arg);
            } else {
                logger.error("parse error: option not recognised by cadical! "
                             "(supplied: %s)",
                             arg.c_str());
                return 1;
            }
        }
    }
    options.verbosity.set(_verbosity);
    logger.verbosity = _verbosity;

    if (positionalPaths.size() > 2) {
        logger.error(
            "parse error: too many positional parameters supplied! wont "
            "continue!");
        return 1;
    }
    if (positionalPaths.size() > 0) {
        options.cnfPath.set(positionalPaths[0]);
    }
    if (positionalPaths.size() > 1) {
        options.icnfPath.set(positionalPaths[1]);
    }

    logger.section(0, "banner", false);

    solver->build(stdout);
    logger.section(0, "parsed arguments", false);
    logger.msg(0, "Using the following settings:");
    for (auto option : options.intOptions) {
        if (option->get() != option->def) {
            logger.msg(0, " %-25s = %d", option->name, option->get());
        }
    }
    for (auto option : options.stringOptions) {
        if (option->get() != option->def) {
            logger.msg(0, " %-25s = %s", option->name,
                        option->get().c_str());
        }
    }
    if (!options.cadicalOptions.empty()) {
        logger.msg(0, "Passing the following settings to CaDiCaL:");
        for (auto & option : options.cadicalOptions) {
            solver->set_long_option(option.c_str());
            logger.msg(0, " %s", option.c_str());
        }
    }

    logger.section(0, "parsing input");

    if (!read_cnf(solver.get(), options.cnfPath.get().c_str(), 1, &logger)) {
        logger.error("couldnt read file %s. stopping!",
                        options.cnfPath.get().c_str());
        return 1;
    }

    std::vector<std::vector<int>> cubes;
    std::vector<int> values;

    // solver->limit("localsearch", options.rounds.get());
    // solver->limit("conflicts", 0);
    // (void) solver->solve();


    // std::vector<std::pair<int, int>> broken = solver->localsearch_most_broken_with_counts(options.depth.get());
    // values.reserve(broken.size());
    // for (auto pair : broken) {
    //     values.push_back(pair.first);
    // }
    // std::vector<std::pair<int, int>> flips = solver->localsearch_most_flipped_with_counts(options.depth.get());
    // values.reserve(flips.size());
    // for (auto pair : flips) {
    //     values.push_back(pair.first);
    // }
    // static_tree(values, cubes);
    // write_icnf(options.cnfPath.get().c_str(), options.icnfPath.get().c_str(),
    //            cubes);
    // localsearch_test_broken(solver, options.depth.get(), options.rounds.get());
    // localsearch_with_propagate(solver, options.depth.get(), options.rounds.get(), values);
    // static_tree(values, cubes);

    std::vector<int> current_cube;
    std::vector<int> lit_candidates;
    // solver->simplify();
    logger.msg(0, "starting to generate cubes for %s", options.cnfPath.get().c_str());
    localsearch_propagate_recursive(solver.get(), current_cube, cubes, lit_candidates, options.depth.get(), options.lsDepth.get(), options.rounds.get());
    write_icnf(options.cnfPath.get().c_str(), options.icnfPath.get().c_str(), cubes);
    logger.msg(0, "generated cubes: %d (written to %s)", static_cast<int>(cubes.size()), options.icnfPath.get().c_str());
    return 0;
}
