#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-three.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B three_loss.py "$work/patterns"
g++ -std=c++17 -O3 -Wall -Wextra -march=native three_loss.cpp -o "$work/check"
"$work/check" "$work/patterns"
