#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-ten-losses.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -march=native -Wall -Wextra ten_losses.cpp -o "$work/check"
"$work/check"
python3 -B hexagon.py
