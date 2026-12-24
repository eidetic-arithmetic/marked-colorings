#!/usr/bin/env bash
# Run from stahl-next with leancap-run bash replay-two.sh.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 -B two_cases.py "$work"
flags=(-O3 -Wall -Wextra -march=native -std=c++17)
g++ "${flags[@]}" two_forced.cpp -o "$work/forced"
"$work/forced" "$work/cases10" "$work/cases11" "$work/cases12" "$work/cases13"
for m in 9 10; do
  g++ "${flags[@]}" -DSMALL_MARKED_ORDER="$m" two_small.cpp -o "$work/small$m"
  "$work/small$m" "$work/list$m" "$work/cases$m"
done
