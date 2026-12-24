#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-strict-lists.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -march=native -Wall -Wextra strict_lists.cpp -o "$work/check"
"$work/check"
