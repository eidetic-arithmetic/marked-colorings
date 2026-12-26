#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: bash replay-rank-five.sh [all | stage ...]

The default is all. Selected stages run once each in the order below.

  arithmetic    Grouped first-failure arithmetic, compared with five.txt
  upper         Subsidiary checks for orders 26 and 27
  sixteen       Selected checks for the first-failure exclusion at order 16
  cores         Opposite-core bounds, singleton deletion and reservation tests
  profiles      Residual order 13 and reduction to the final profiles
  final         Four assignments at 15 and the palette bounds at 16
  alternatives  Residual payments and the independent shorter-cycle proof

See Rank-Five-Replay.md for prerequisites and the proof locations.
EOF
}

stages=(arithmetic upper sixteen cores profiles final alternatives)
requested=" ${*:-all} "
case $requested in
    ' -h '|' --help ') usage; exit 0 ;;
    ' all ') requested=" ${stages[*]} " ;;
    *)
        for stage in "$@"; do
            case $stage in
                arithmetic|upper|sixteen|cores|profiles|final|alternatives) ;;
                *) printf 'Unknown stage: %s\n' "$stage" >&2; usage >&2; exit 2 ;;
            esac
        done
        ;;
esac

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 PYTHONUNBUFFERED=1
python3 -B -c 'if not __debug__: raise SystemExit("Enable Python assertions before replaying.")'

if [[ $requested == *' arithmetic '* ]]; then
    python3 -B -c 'import numpy' || {
        printf 'Install NumPy for the grouped arithmetic replay.\n' >&2
        exit 1
    }
fi
if [[ $requested == *' upper '* || $requested == *' sixteen '* || $requested == *' cores '* ||
      $requested == *' profiles '* || $requested == *' final '* ]]; then
    python3 -B - <<'PY'
from importlib.metadata import PackageNotFoundError, version

try:
    installed = version("python-sat")
except PackageNotFoundError:
    raise SystemExit("Install python-sat==1.9.dev27 for the selected replay stages.") from None
if installed != "1.9.dev27":
    raise SystemExit(f"The selected stages require python-sat==1.9.dev27. Found {installed}.")
from pysat.solvers import Solver

for name in ("glucose4", "m22"):
    with Solver(name=name):
        pass
PY
fi
if [[ $requested == *' sixteen '* ]]; then
    command -v "${CXX:-g++}" >/dev/null || {
        printf 'Install g++ or set CXX to a C++17 compiler for the sixteen stage.\n' >&2
        exit 1
    }
fi

run_python() {
    printf '>>> python3 -B %s\n' "$*"
    python3 -B "$@"
}

run_cpp_checks() (
    work=$(mktemp -d)
    trap 'rm -rf -- "$work"' EXIT
    for source in "$@"; do
        printf '>>> Compile and run %s\n' "$source"
        "${CXX:-g++}" -std=c++17 -O3 "$source" -o "$work/check"
        "$work/check"
    done
)

for stage in "${stages[@]}"; do
    if [[ $requested != *" $stage "* ]]; then
        continue
    fi
    printf '\n==> %s\n' "$stage"
    case $stage in
        arithmetic)
            printf '>>> python3 -B five.py | diff -u five.txt -\n'
            python3 -B five.py | diff -u five.txt -
            printf 'five.py output matches five.txt.\n'
            ;;
        upper)
            # The order-27 prerequisites include the shared unit-block checks.
            bash replay-order27.sh prerequisites
            for script in upper_triples upper_four upper_hard; do
                run_python "$script.py"
            done
            # This also runs both rainbow scripts used at order 27.
            bash replay-order26.sh rainbow
            ;;
        sixteen)
            for script in ten16 four16 two16 high16 nine16 distinct_leaf_centers exterior_spectrum; do
                run_python "$script.py"
            done
            run_cpp_checks triangle_sixteen.cpp opposite_pairs.cpp seven_lists.cpp opposite_three.cpp
            run_python Five-Lift.py
            run_python five_lift_parity.py
            ;;
        cores)
            for script in upper25_cores upper25_five upper25_deficient upper25_quartic_budget upper25_overlap; do
                run_python "$script.py"
            done
            run_python upper25_stable_budget.py 13 2
            run_python upper25_stable_budget.py 14 2
            run_python upper25_stable_budget.py 13 3
            run_python upper25_stable_budget.py 15 3
            ;;
        profiles)
            for script in upper25_two_columns upper25_three_columns upper25_thirteen \
                          upper25_center_restriction upper25_adaptive; do
                run_python "$script.py"
            done
            ;;
        final)
            run_python upper25_five_rows.py
            run_python upper25_palette_thirteen.py
            run_python upper25_palette_singleton.py
            ;;
        alternatives)
            run_python residual_payments.py
            run_python residual_cycles.py
            run_python six_names.py
            ;;
    esac
    printf 'Completed %s.\n' "$stage"
done
