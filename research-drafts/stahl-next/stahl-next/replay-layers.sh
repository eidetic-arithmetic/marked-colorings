#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-layers.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B retained_pairs.py
python3 -B pair_layers.py "$work/graphs"
g++ -O3 -std=c++17 -Wall -Wextra -march=native ordinary_pairs.cpp -o "$work/graphs-check"
"$work/graphs-check" "$work/graphs"
