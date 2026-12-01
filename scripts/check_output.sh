#!/bin/sh

if [ "$#" -lt 1 ] ; then
    echo "usage: $(basename "$0") <starting cnf> <proof dir>"
    exit 1
fi

IN_CNF=$1
PROOF_DIR=$1
shift 2 # give the rest to march_cu


if [ ! -d "$PROOF_DIR" ] ; then
    echo "proof path must be a folder" >&2
    exit 1
fi

if ! ( set -- "$PROOF_DIR"/*.proof; [ -e "$1" ] ) ; then
    echo "no .proof files in $PROOF_DIR" >&2
    exit 1
fi

if ! ( set -- "$PROOF_DIR"/*.post; [ -e "$1" ] ) ; then
    echo "no .post files in $PROOF_DIR" >&2
    exit 1
fi

for proof in "$PROOF_DIR"/*.proof; do
    if [ ! -f "$proof" ] ; then
        echo "$proof not a file"
        continue
    fi
    ./test/lidrup-check/lidrup-check $proof
done
