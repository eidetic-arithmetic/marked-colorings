#!/usr/bin/env bash
set -euo pipefail

usage() {
    cat <<'EOF'
Usage: bash replay-rank-five-supplement.sh [all | stage ...]

  small       Additional first-failure checks through order fifteen
  traces      Matching and trace selection at order sixteen
  weights     Exclusions down to five unit marks at order sixteen
  lift        The deficient four-set and the eleven-point profile

The default is all. Requested stages run once in this order.
See Rank-Five-Supplement.md for the proof locations.
EOF
}

stages=(small traces weights lift)
requested=" ${*:-all} "
case $requested in
    ' -h '|' --help ') usage; exit 0 ;;
    ' all ') requested=" ${stages[*]} " ;;
    *)
        for stage in "$@"; do
            case $stage in
                small|traces|weights|lift) ;;
                *) printf 'Unknown stage: %s\n' "$stage" >&2; usage >&2; exit 2 ;;
            esac
        done
        ;;
esac

cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
export PYTHONDONTWRITEBYTECODE=1 PYTHONHASHSEED=0 PYTHONUNBUFFERED=1
python3 -B -c 'if not __debug__: raise SystemExit("Enable Python assertions before replaying.")'

if [[ $requested == *' lift '* ]]; then
    python3 -B - <<'PY'
from importlib.metadata import PackageNotFoundError, version

try:
    installed = version("python-sat")
except PackageNotFoundError:
    raise SystemExit("Install python-sat==1.9.dev27 for the lift stage.") from None
if installed != "1.9.dev27":
    raise SystemExit(f"The lift stage needs python-sat==1.9.dev27. Found {installed}.")
from pysat.solvers import Solver

for name in ("glucose4", "m22"):
    with Solver(name=name):
        pass
PY
fi

work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
read -r -a compiler_flags <<< "${CXXFLAGS--march=native}"

run_python() {
    printf '>>> python3 -B %s\n' "$*"
    python3 -B "$@"
}

run_cpp() {
    local source=$1
    shift
    printf '>>> Compile %s' "$source"
    if (( $# )); then printf ' %s' "$@"; fi
    printf '\n'
    "${CXX:-g++}" -std=c++17 -O3 "${compiler_flags[@]}" -UNDEBUG "$source" "$@" -o "$work/check"
}

for stage in "${stages[@]}"; do
    if [[ $requested != *" $stage "* ]]; then
        continue
    fi
    printf '\n==> %s\n' "$stage"
    case $stage in
        small)
            python3 -B - <<'PY'
from large_thirteen import shadow

charges = [shadow(diversity, 6, 4) - diversity for diversity in range(1, 28)]
assert charges == [14, 23, 28, 30, 30, 29, 28, 37, 42,
                   44, 44, 43, 42, 47, 49, 49, 48, 47,
                   49, 49, 48, 47, 47, 46, 45, 44, 43]
assert all(charge >= 12 + 2 * min(diversity, 8)
           for diversity, charge in enumerate(charges, 1))
assert min(charges[8:]) >= 42
print("Twelve-point shadow charges checked for 27 diversities.")
PY
            run_python trace_bound.py
            run_python three_thirteen.py
            run_python paired_thirteen.py
            run_python fifteen_repairs.py
            run_python hexagon.py
            run_python triple_fourteen.py
            for source in five_losses six_losses six_centers square_cover \
                          triple_lists mixed_lists strict_lists last_triples; do
                run_cpp "$source.cpp"
                "$work/check"
            done
            run_cpp cycle_cover.cpp
            "$work/check"
            "$work/check" 12
            run_cpp cycle_cover.cpp -DSEVEN_PAIRS
            "$work/check"
            "$work/check" 7
            run_cpp ten_losses.cpp
            "$work/check"
            ;;
        traces)
            python3 -B - <<'PY'
from math import comb

def choose(n, k):
    return comb(n, k) if 0 <= k <= n else 0

for m in range(12, 24):
    for a in range(2, m - 1):
        for b in range(2, a + 1):
            for shared in range(b + 1):
                neighbors = a + b - shared
                for joined in (0, 1):
                    edges = a + b + joined
                    if neighbors > m - 2 or edges > m:
                        continue
                    covers = (choose(m - 2, 2) + choose(m - 2 - a, 3 - a)
                              + choose(m - 2 - b, 3 - b)
                              + (1 - joined) * choose(m - 2 - neighbors, 4 - neighbors))
                    assert covers + edges <= choose(m, 2) or edges <= 4
print("Two-vertex tail bounds checked for orders sixteen through twenty-seven.")
PY
            run_python triangle_boundary.py
            run_python trace_selection.py
            run_python trace_completion.py
            for check in arithmetic selection; do
                printf '>>> python3 -B trace-audit/%s.py\n' "$check"
                python3 -B "trace-audit/$check.py" | tee "$work/$check.log"
                diff -u "trace-audit/$check.log" "$work/$check.log"
            done
            run_cpp trace-audit/pools.cpp
            "$work/check" | tee "$work/pools.log"
            diff -u trace-audit/pools.log "$work/pools.log"
            run_python opposite_eight.py
            run_python matching44.py
            ;;
        weights)
            for script in lower16_five lower16_paid lower16_unit_profiles lower16_block \
                          lower16_six_columns lower16_six_block three_pencils size_369; do
                run_python "$script.py"
            done
            python3 -B - <<'PY'
from lower16_unit_profiles import rows

for weight, small_limit in ((5, 11), (6, 10), (7, 8)):
    survivors = [row for row in rows(weight, weight) if row[-1] >= 0]
    assert max(row[0] for row in survivors) == small_limit
    if weight == 7:
        assert all(row[2] >= 1 for row in survivors)
print("Unit profile limits checked, including a marked Hilton–Milner center at seven.")
PY
            run_cpp lower16_800.cpp
            "$work/check"
            run_python distinct_leaf_centers.py --five
            run_python distinct_leaf_centers.py --selection 7 8 9 | tee "$work/selection.log"
            diff -u <(printf 'Decorated systems after orientation: %s\n' 22 696 752) \
                <(sed -n '/^Decorated systems after orientation: /p' "$work/selection.log")
            ;;
        lift)
            for script in lower16_cores lower16_extension lower16_surplus lower16_split \
                          exterior_links Five-Lift-Witness; do
                run_python "$script.py"
            done
            ;;
    esac
    printf 'Completed %s.\n' "$stage"
done
