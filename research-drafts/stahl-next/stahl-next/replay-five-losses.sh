#!/usr/bin/env bash
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -Wall -Wextra -O3 five_losses.cpp -o "$work/check"
"$work/check"
