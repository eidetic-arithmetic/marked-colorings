#!/usr/bin/env bash
# From stahl-next use leancap-run bash replay-retained.sh [12|13 [00|10|11|check [direct]]].
set -euo pipefail
if (( $# > 3 )); then exit 2; fi
if (( $# == 3 )) && [[ $3 != direct ]]; then exit 2; fi
case ${1:-all} in
    all) orders=(12 13) ;;
    12|13) orders=("$1") ;;
    *) exit 2 ;;
esac
case ${2:-all} in
    all|00|10|11|check) mode=${2:-all} ;;
    *) exit 2 ;;
esac

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for n in "${orders[@]}"; do
    if [[ $n == 12 ]]; then cutoff=81; else cutoff=90; fi
    python3 -B large_eleven.py "$work/list" "$cutoff"
    flags=(-O3 -Wall -Wextra -march=native -std=c++17 -DRETAINED_ORDER="$n")
    if [[ $mode == all || $mode == check ]]; then
        g++ "${flags[@]}" retained_checks.cpp -o "$work/checks"
        "$work/checks" "$work/list"
    fi
    if [[ $mode == check ]]; then continue; fi
    g++ "${flags[@]}" retained_search.cpp -o "$work/search"
    for row in 00 10 11; do
        if [[ $mode == all || $mode == "$row" ]]; then
            "$work/search" "$work/list" "${row:0:1}" "${row:1:1}" "${@:3}"
        fi
    done
done
