#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-six-centers.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -march=native -Wall -Wextra six_centers.cpp -o "$work/check"
"$work/check"
python3 -B fourteen_centers.py
python3 -B triple_fourteen.py
