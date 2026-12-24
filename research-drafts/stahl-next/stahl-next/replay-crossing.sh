#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-crossing.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B crossing_degree.py "$work/graphs"
g++ -O3 -std=c++17 -Wall -Wextra -march=native ordinary_pairs.cpp -o "$work/check"
"$work/check" "$work/graphs" crossing
