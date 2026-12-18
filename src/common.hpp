#include "cadical/cadical.hpp"
#include <algorithm>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <mutex>

#include "cadical/terminal.hpp"

template <typename OptionType> struct iCadicalOption {
    const char * name;
    const char * description;
    OptionType def;
    OptionType val;
    iCadicalOption(const char * name, const char * description, OptionType def)
        : name(name), description(description), def(def), val(def) {}
    void set(OptionType value) { val = std::move(value); }
    OptionType & get() { return val; }

    bool changed() {
        return def != val;
    }
};

struct Logger {
    int verbosity = 0;
    std::mutex mutex;

    void vmsg(int worker_id, int level, bool no_c, bool newline, const char * fmt, va_list ap) {
        if (verbosity < level) return;
        const std::lock_guard<std::mutex> msg_lock(mutex);
        if (worker_id >= 0) {
            if (no_c) {
                std::printf("%d ", worker_id);
            } else {
                std::printf("c %d ", worker_id);
            }
        } else {
            if (!no_c) {
                std::printf("c ");
            }
        }
        std::vprintf(fmt, ap);
        if (newline) {
            std::printf("\n");
        }
    }

    __attribute__((format(printf, 3, 4)))
    void msg(const int level, const char * fmt, ...) {
        va_list ap;
        va_start(ap, fmt);
        vmsg(-1, level, false, true, fmt, ap);
        va_end(ap);
    }
    __attribute__((format(printf, 3, 4)))
    void msg_plain(const int level, const char * fmt, ...) {
        va_list ap;
        va_start(ap, fmt);
        vmsg(-1, level, true, false, fmt, ap);
        va_end(ap);
    }

    __attribute__((format(printf, 3, 4)))
    void msg_nonl(const int level, const char * fmt, ...) {
        va_list ap;
        va_start(ap, fmt);
        vmsg(-1, level, false, false, fmt, ap);
        va_end(ap);
    }


    __attribute__((format(printf, 2, 3)))
    void error(const char * fmt, ...) {
        va_list ap;
        va_start(ap, fmt);
        std::fprintf(
            stderr, "%sicadical: %serror:%s ", CaDiCaL::terr.bold_code(),
            CaDiCaL::terr.bright_red_code(), CaDiCaL::terr.normal_code());
        std::vfprintf(stderr, fmt, ap);
        std::fprintf(stderr, "\n");
        va_end(ap);
    }

    void section(int level, const char * title,
                        bool lineBefore = true) {
        int len = std::snprintf(nullptr, 0, " --- [ %s ] ", title);
        int dashCount = 80 - len;
        if (lineBefore) {
            msg(level, "");
        }
        msg(level, "%s--- [ %s%s%s%s ] %s%s\nc", CaDiCaL::tout.blue_code(),
             CaDiCaL::tout.bold_code(), title, CaDiCaL::tout.normal_code(),
             CaDiCaL::tout.blue_code(), std::string(dashCount, '-').c_str(),
             CaDiCaL::tout.normal_code());
    }
};

bool read_cnf(CaDiCaL::Solver * solver, const std::string & file_path, int strict, Logger * log, std::vector<std::vector<int>> * cubes = nullptr) {
    bool isIncremental; // iCNF-Header gefunden?
    int vars;           // größte Variablen-ID
    std::vector<int> assumptions;
    const char * err;

    if (file_path == "<stdin>") {
        err = solver->read_dimacs(stdin, file_path.c_str(), vars, strict, isIncremental,
                                  assumptions);
    } else {
        err = solver->read_dimacs(file_path.c_str(), vars, strict,
                                               isIncremental, assumptions);
    }

    // returns error with message if parsing failed. else just null
    if (err) {
        log->msg(0, "err: parsing failed: %s", err);
        return false;
    }

    // cubes are just a flat array and Cadical doesnt return the num so we have
    // to go through it again
    if (cubes) {
        int lastElem = 0;
        for (auto elem : assumptions) {
            if (!lastElem) {
                cubes->emplace_back(); // start with new cube
            }
            if (!elem) {
                lastElem = 0;
            } else {
                cubes->back().push_back(elem);
                lastElem = elem;
            }
        }
    }
    assumptions.clear();
    return true;
}
