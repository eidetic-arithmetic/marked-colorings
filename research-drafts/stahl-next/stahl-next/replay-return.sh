#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-return.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B -c 'from two_cases import catalog, Path, sys; catalog(9, 49, Path(sys.argv[1]))' "$work/list"
flags=(-O3 -Wall -Wextra -march=native -std=c++17)
g++ "${flags[@]}" return_nine.cpp -o "$work/nine"
"$work/nine"
g++ "${flags[@]}" return_mark.cpp -o "$work/marked"
"$work/marked" "$work/list"
