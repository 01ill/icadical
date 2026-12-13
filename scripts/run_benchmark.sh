#!/usr/bin/env bash
set -euo pipefail

if [ $# -lt 1 ] ; then
    echo "usage: $(basename "$0") <icnf folder> [output.csv] [num_workers] [runs]" >&2
    exit 1
fi


ICNF_PATH="$1"
CSV_PATH="${2:-results.csv}"
WORKERS="${3:-8}"
TIMES="${4:-1}"
RUN_PATH="$OUT_PATH/RUN_$RUN_ID"

ICADICAL_PATH=./build/icadical
# CADICAL_PATH=./build/cadical
# ILINGELING_PATH=~/repos/lingeling/ilingeling

if [ ! -d "$ICNF_PATH" ] ; then
    echo "icnf folder must be a folder" >&2
    exit 1
fi

if [ ! -x $ICADICAL_PATH ] ; then
    echo "icadical couldnt be found at $ICADICAL_PATH"
    exit 1
fi

shopt -s nullglob
icnf_files=("$DIR"/*.icnf)
if [ ${#icnf_files[@]} -eq 0 ]; then
    echo "no .icnf files in $ICNF_PATH" >&2
    exit 1
fi

files=$(IFS=,; echo "${icnf_files[*]}")

hyperfine -i --runs "$TIMES" --export-csv "$CSV_PATH" -L file "$files" "$ICADICAL_PATH --num-workers $WORKERS \"{file}\""
