#!/usr/bin/env bash
set -euo pipefail

if [ $# -lt 1 ] ; then
    echo "usage: $(basename "$0") <cnf folder> [output.csv] [runs]" >&2
    exit 1
fi


CNF_PATH="$1"
CSV_PATH="${2:-results.csv}"
TIMES="${3:-1}"

# ICADICAL_PATH=./build/icadical
CADICAL_PATH=cadical
# ILINGELING_PATH=~/repos/lingeling/ilingeling

if [ ! -d "$CNF_PATH" ] ; then
    echo "cnf folder must be a folder" >&2
    exit 1
fi

if [ ! -x $CADICAL_PATH ] ; then
    echo "cadical couldnt be found at $CADICAL_PATH"
    exit 1
fi

shopt -s nullglob
cnf_files=("$CNF_PATH"/*.cnf)
if [ ${#cnf_files[@]} -eq 0 ]; then
    echo "no .cnf files in $CNF_PATH" >&2
    exit 1
fi

files=$(IFS=,; echo "${cnf_files[*]}")

hyperfine -i --runs "$TIMES" --export-csv "$CSV_PATH" -L file "$files" "$CADICAL_PATH --num-workers $WORKERS \"{file}\""
