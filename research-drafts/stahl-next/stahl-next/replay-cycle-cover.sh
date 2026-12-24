#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-cycle-cover.sh [11|12|6|7].
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
flags=()
args=()
case "${1-11}" in
    11) ;;
    12) args=(12) ;;
     6) flags=(-DSEVEN_PAIRS) ;;
     7) flags=(-DSEVEN_PAIRS); args=(7) ;;
    *) echo 'expected budget 11 or 12 on thirteen points, 6 or 7 on fourteen' >&2; exit 1 ;;
esac
g++ -std=c++17 -O3 -march=native -Wall -Wextra "${flags[@]}" cycle_cover.cpp -o "$work/check"
"$work/check" "${args[@]}"
