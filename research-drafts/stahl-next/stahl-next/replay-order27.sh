#!/usr/bin/env bash
# leancap-run bash replay-order27.sh [prerequisites|price|rainbow]
# Run in stahl-next. The rainbow tests use python-sat==1.9.dev27.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
if (( $# > 1 )); then exit 2; fi
case ${1:-all} in
    all|prerequisites|price|rainbow) stage=${1:-all} ;;
    *) exit 2 ;;
esac
python3 -c 'import sys; sys.exit(0 if __debug__ else "Assertions required")'
if [[ $stage == all || $stage == prerequisites ]]; then
    for step in check_ten27 check_nine27 check_eight_double27 check_seven_double27 \
                check_six_no_hm27 check_six_core27 four_profiles27 unit_profiles27 \
                all_unit_blocks six_witness check_six_unit check_two_repeats; do
        echo "$step"
        python3 "$step.py"
    done
fi
if [[ $stage == all || $stage == rainbow ]]; then
    echo 'Joint rainbow comparisons'
    python3 rainbow_joint25.py
    echo 'Damaged four-set'
    python3 rainbow_damage.py
fi
if [[ $stage == all || $stage == price ]]; then
    python3 check_upper.py
fi
echo "Order 27 checks completed ($stage)"
