#!/usr/bin/env bash
# Extra dependencies for orders 17 and up. See Rank-Five-Audit.md.
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 PYTHONUNBUFFERED=1
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
python3 -B -c 'if not __debug__: raise SystemExit("Enable Python assertions.")'

run_python() {
    printf '>>> python3 -B %s\n' "$*"
    python3 -B "$@"
}

run_cpp() (
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    printf '>>> Compile and run %s\n' "$1"
    "${CXX:-g++}" -O3 -std=c++17 "$1" -o "$work/check"
    "$work/check"
)

if (( $# == 0 )); then set -- prices conflicts rows; fi
for group in "$@"; do
    case $group in
        prices)
            # Support five at 27 and above. Order 28 also has two direct checks.
            run_cpp rainbow_greedy.cpp
            for script in test28 audit28 upper_wedges; do
                run_python "$script.py"
            done
            # Use one worker, including for the two additional erased pairs.
            run_python -c 'import rainbow_damage as rd
cases = list(rd.patterns())
assert len(cases) == 26
for case in cases:
    _, proof = rd.check(case)
    assert proof != "SAT", case
print("Damaged sides with two erasures", len(cases))'
            ;;
        conflicts)
            run_python triangle_orders.py
            run_cpp triangle_one.cpp
            # The a=9 rank-four bound, then the conflict price for *each* mass.
            for script in multiple_loss upper25_tradeoff upper25_mass upper25_balance \
                          upper25_seven upper25_six; do
                run_python "$script.py"
            done
            ;;
        rows)
            # The unprojected ten-point lift has four different starting cases.
            run_python Five-Lift.py --upper
            for script in five_lift_marked five_lift_cover eleven_all_weights \
                          upper25_square upper25_palette_growth opposite_surplus \
                          opposite_intervals; do
                run_python "$script.py"
            done
            run_python five_lift_cover.py --all
            ;;
        *)
            printf 'Expected prices, conflicts or rows, got %s\n' "$group" >&2
            exit 2
            ;;
    esac
    printf 'Completed %s.\n' "$group"
done
