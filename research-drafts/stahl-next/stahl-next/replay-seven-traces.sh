#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-seven-traces.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B seven_traces.py > "$work/words"
g++ -std=c++17 -Wall -Wextra -march=native -O3 seven_traces.cpp -o "$work/check"
"$work/check" < "$work/words"
