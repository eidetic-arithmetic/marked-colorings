#!/usr/bin/env bash
# leancap-run bash replay-order26.sh [prerequisites|price|rainbow]
# Run in stahl-next with NumPy. The rainbow tests use python-sat==1.9.dev27.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
if (( $# > 1 )); then exit 2; fi
case ${1:-all} in
    all|prerequisites|price|rainbow) stage=${1:-all} ;;
    *) exit 2 ;;
esac
python3 -c 'import sys; sys.exit(0 if __debug__ else "Assertions required")'
if [[ $stage == all || $stage == prerequisites ]]; then
    for step in all_unit_blocks six_witness check_six_unit check_two_repeats \
                upper_triples upper_four upper_hard; do
        echo "$step"
        python3 "$step.py"
    done
fi
if [[ $stage == all || $stage == rainbow ]]; then
    for step in rainbow_joint25 rainbow_joint24 rainbow_double26 upper_damage; do
        echo "$step"
        python3 "$step.py"
    done
fi
if [[ $stage == all || $stage == price ]]; then
    python3 check_upper26.py
fi
echo "Order 26 checks completed ($stage)"
