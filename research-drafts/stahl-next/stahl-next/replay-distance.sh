#!/usr/bin/env bash
# From stahl-next run leancap-run bash replay-distance.sh [bounds|small|middle|last].
# The argument is optional. Without it the four stages run in order.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
if (( $# > 1 )); then exit 2; fi
case ${1:-all} in
    all|bounds|small|middle|last) stage=${1:-all} ;;
    *) exit 2 ;;
esac
python3 -c 'import sys; sys.exit(0 if __debug__ else "Assertions required")'

if [[ $stage == all || $stage == bounds ]]; then
    echo 'Order, mass and single-class estimates'
    python3 four.py | diff -u four.txt -
    for src in triangle_radius radius_core pinned endpoints neighborhood_price; do
        echo "$src"
        python3 "$src.py"
    done
fi

if [[ $stage == all || $stage == small ]]; then
    echo 'Nine, ten and eleven points'
    bash replay27.sh
    bash replay11.sh
    python3 layers.py
fi

if [[ $stage == all || $stage == middle ]]; then
    echo 'Saving at least three names'
    python3 multiple_loss.py
    echo 'Saving two names'
    python3 two_savings.py
    for step in three layers marked-radius two crossing return return-ten return-eleven independent; do
        echo "replay-$step.sh"
        bash "replay-$step.sh"
    done
fi

if [[ $stage == all || $stage == last ]]; then
    echo 'Twelve and thirteen retained points'
    bash replay-retained.sh
fi
echo "Distance checks completed ($stage)"
