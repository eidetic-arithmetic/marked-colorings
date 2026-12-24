#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-five-edges.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -march=native -Wall -Wextra five_edges.cpp -o "$work/check"
"$work/check"
python3 -B five_edges.py
