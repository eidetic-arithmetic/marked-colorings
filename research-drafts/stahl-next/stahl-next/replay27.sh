#!/usr/bin/env bash
# Run from stahl-next. Scratch executables and derived tables can be discarded.
set -euo pipefail
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
python3 dominant.py
python3 nine_orbits.py > "$work/reps"
for n in nine_flow ten four-roles two_pairs one_pair; do
    g++ -O3 -march=native -std=c++17 -Wall -Wextra "$n.cpp" -o "$work/$n"
    if [ "$n" = four-roles ]; then
        "$work/$n" 4
    elif [ "$n" != one_pair ]; then
        "$work/$n" < "$work/reps"
    fi
done
python3 pair_profiles.py > "$work/profiles"
"$work/one_pair" "$work/profiles" < "$work/reps" | python3 pair_requirements.py

# All point weights at nine and ten, using the preceding unmarked ten bound.
g++ -O3 -march=native -std=c++17 -Wall -Wextra marked_small.cpp -o "$work/marked_small"
"$work/marked_small" unmarked
"$work/marked_small"
