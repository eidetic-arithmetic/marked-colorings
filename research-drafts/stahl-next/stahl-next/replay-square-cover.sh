#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-square-cover.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -march=native -Wall -Wextra square_cover.cpp -o "$work/check"
"$work/check"
python3 -B hexagon.py
