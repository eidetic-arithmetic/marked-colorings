#!/usr/bin/env bash
set -euo pipefail
ROOT=$(cd "${1:?certificate directory}" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
export LEAN_PATH=.
: "${LEAN_BIN:?path to Lean 4.36 bin directory}"
"$LEAN_BIN/lean" -o RUP.olean RUP.lean
"$LEAN_BIN/lean" -o StahlFour.olean StahlFour.lean
"$LEAN_BIN/lean" -o StarSeparation.olean StarSeparation.lean
"$LEAN_BIN/lean" -o CNFBridge.olean CNFBridge.lean
"$LEAN_BIN/lean" -o OneMark.olean OneMark.lean
"$LEAN_BIN/lean" PairPrices.lean
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
gzip -dc "$ROOT/n11-e1.cnf.gz" > "$scratch/one-mark.cnf"
STAHL_CNF="$scratch/one-mark.cnf" "$LEAN_BIN/lean" Compare.lean
