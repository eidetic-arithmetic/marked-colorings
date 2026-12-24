#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-return-ten.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B large_eleven.py "$work/list" 67
g++ -O3 -Wall -Wextra -march=native -std=c++17 return_ten.cpp -o "$work/ten"
"$work/ten" "$work/list"
