#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "${1:?certificate directory}" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export LEAN_PATH=.
: "${LEAN_BIN:?path to Lean 4.36 bin directory}"
for module in RUP StahlFour CNFBridge OneMark CNFMore CNFMoreCases CNFMoreInstances; do
 "$LEAN_BIN/lean" -o "$module.olean" "$module.lean"
done
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
for f in "$ROOT"/*.cnf.gz; do
 gzip -dc "$f" > "$scratch/$(basename "$f" .gz)"
done
(cd "$scratch" && sha256sum *.cnf)
STAHL_CNFS="$scratch" "$LEAN_BIN/lean" CNFMoreCompare.lean
