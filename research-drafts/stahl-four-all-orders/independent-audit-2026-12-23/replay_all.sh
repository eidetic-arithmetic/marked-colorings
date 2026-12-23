#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C
ROOT=$(cd "${1:?certificate directory}" && pwd)
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
: "${LEAN_BIN:?path to Lean 4.36 bin directory}"
"$LEAN_BIN/lean" -c RUP.c RUP.lean
"$LEAN_BIN/leanc" -O3 -o verify-rup RUP.c
g++ -O3 -std=c++17 convert_drup.cpp -o convert_drup
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
for cnfgz in "$ROOT"/*.cnf.gz; do
  name=$(basename "$cnfgz" .cnf.gz)
  gzip -dc "$cnfgz" > "$scratch/formula.cnf"
  gzip -dc "$ROOT/$name.drup.gz" > "$scratch/proof.drup"
  python3 - "$ROOT/$name.json" "$scratch/formula.cnf" "$scratch/proof.drup" <<'PY'
import hashlib, json, pathlib, sys
r = json.load(open(sys.argv[1]))
for key, path in zip(('cnf_sha256','proof_sha256' if 'proof_sha256' in r else 'drup_sha256'), sys.argv[2:]):
    assert hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest() == r[key]
PY
  ./convert_drup "$scratch/formula.cnf" "$scratch/proof.drup" > "$scratch/proof.lrup"
  echo "CASE $name"
  sha256sum "$scratch/formula.cnf" "$scratch/proof.drup" "$scratch/proof.lrup"
  ./verify-rup "$scratch/formula.cnf" "$scratch/proof.lrup"
done
echo "ALL CONCRETE TRACES ACCEPTED"
