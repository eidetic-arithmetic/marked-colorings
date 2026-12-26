#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-marked-radius.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -O3 -std=c++17 -Wall -Wextra -march=native marked_radius_graphs.cpp -o "$work/graphs"
for weight in 1 2; do
    python3 -B marked_radius_audit.py "$weight" "$work/$weight"
    "$work/graphs" "$work/$weight"
done
