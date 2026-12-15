#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."

checks_only=false
verification_mode=full
if [[ $# -gt 1 ]]; then
  printf 'Usage: bash scripts/verify.sh [--checks-only]\n' >&2
  exit 2
fi
case "${1:-}" in
  '') ;;
  --checks-only) checks_only=true; verification_mode=checks-only ;;
  *) printf 'Usage: bash scripts/verify.sh [--checks-only]\n' >&2; exit 2 ;;
esac

# Keep diagnostics on both success and failure, outside the release by default.
log_dir=${VERIFY_LOG_DIR:-$(mktemp -d "${TMPDIR:-/tmp}/marked-colorings-verify.XXXXXX")}
mkdir -p "$log_dir"
log_dir=$(cd "$log_dir" && pwd)
printf 'Verification logs: %s\n' "$log_dir"
trap 'verification_status=$?; printf "Mode: %s\nExit status: %s\n" "$verification_mode" "$verification_status" > "$log_dir/status.txt"; exit "$verification_status"' EXIT

run_logged() {
  local phase=$1
  shift
  printf '\n== %s ==\n' "$phase"
  "$@" 2>&1 | tee "$log_dir/$phase.log"
}

run_logged 01-manifest sha256sum --check --strict SHA256SUMS
run_logged 02-certificate python3 \
  papers/01-fractional-chromatic-denominators/experiments/exact-rise-lp/verify_certificate.py \
  papers/01-fractional-chromatic-denominators/experiments/exact-rise-lp/certificate_13_2.json
if "$checks_only"; then
  printf 'Manifest and exact certificate passed; Lean was not run.\n'
  exit 0
fi

(
  cd formal
  run_logged 03-lean-version lean --version
  run_logged 04-lake-version lake --version
  run_logged 05-mathlib-cache lake exe cache get
  run_logged 06-lean-build lake build
  run_logged 07-axiom-audit lake env lean Audit.lean
)
run_logged 08-audit-comparison python3 scripts/check_axioms.py "$log_dir/07-axiom-audit.log"
# Lake must not silently change the pinned manifest or any other release file.
run_logged 09-manifest-after-build sha256sum --check --strict SHA256SUMS
printf 'Standalone verification passed. Logs: %s\n' "$log_dir"
