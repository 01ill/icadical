#!/bin/sh

if [ "$#" -lt 2 ] ; then
    echo "usage: $(basename "$0") <input file|dir> <output dir> [march options]"
    echo "input and output path have to be supplied!"
    exit 1
fi

INPUT=$1
OUT_DIR=$2
shift 2 # give the rest to march_cu

if [ ! -f "$INPUT" ] && [ ! -d "$INPUT" ] ; then
    echo "input path must be a file or folder" >&2
    exit 1
fi

if [ ! -d "$OUT_DIR" ] ; then
    echo "output dir $OUT_DIR not existing. creating."
    mkdir -p "$OUT_DIR" || exit 1
fi

if ! command -v "march_cu" >/dev/null 2>&1 ; then
    echo "march_cu not found. it needs to be in the directory or the path!" >&2
    exit 1
fi

process_cnf() {
    _cnf=$1
    shift
    _icnf="$OUT_DIR/$(basename "$_cnf" ".cnf").icnf"
    _tmp="${_icnf}.cubes.temp"
    echo "$_cnf -> $_icnf"
    march_cu "$_cnf" -o "$_tmp" -cnf "$@" || { rm -f "$_tmp"; return 1; }
    sed -e 's,^p cnf.*,p inccnf,' "$_cnf" > "$_icnf"
    cat "$_tmp" >> "$_icnf"
    rm -f "$_tmp"
}

if [ -f "$INPUT" ] ; then
    process_cnf "$INPUT" "$@"
else
    if ! ( set -- "$INPUT"/*.cnf; [ -e "$1" ] ) ; then
        echo "no .cnf files in $INPUT" >&2
        exit 1
    fi

    for cnf in "$INPUT"/*.cnf; do
        if [ ! -f "$cnf" ] ; then
            echo "$cnf not a file"
            continue
        fi
        process_cnf "$cnf" "$@"
    done
fi

rm -f "$OUT_DIR/cubes.temp"
