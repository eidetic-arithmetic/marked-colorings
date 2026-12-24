#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-independent.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B independent_gain.py "$work/profiles"
g++ -O3 -Wall -Wextra -march=native -std=c++17 independent_gain.cpp -o "$work/graphs"
"$work/graphs" "$work/profiles"
