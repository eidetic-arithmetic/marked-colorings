#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-return-eleven.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B large_eleven.py "$work/list"
for name in return_eleven return_hm one_eleven; do
    g++ -O3 -Wall -Wextra -march=native -std=c++17 "$name.cpp" -o "$work/$name"
done
"$work/return_eleven" "$work/list"
"$work/return_hm" "$work/list"
"$work/one_eleven" "$work/list" retained
