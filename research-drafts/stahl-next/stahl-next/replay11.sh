#!/usr/bin/env bash
# Run from stahl-next, after replay27.sh for the preceding orders.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
for file in check_two eleven signed_eleven one_eleven marked_small restore_eleven; do
    g++ -std=c++17 -O3 -march=native -Wall -Wextra "$file.cpp" -o "$work/$file"
done
"$work/check_two"
python3 -B large_eleven.py "$work/classes"
"$work/eleven" "$work/classes"
"$work/signed_eleven" "$work/classes"
"$work/one_eleven" "$work/classes"
"$work/marked_small" boundary
"$work/one_eleven" "$work/classes" two
"$work/restore_eleven" "$work/classes"
