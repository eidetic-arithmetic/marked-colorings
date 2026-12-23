#!/bin/sh
# Clean replay of the exact 57 kernel arithmetic certificate rows.
set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT HUP INT TERM
cp "$src/PairPrices.lean" "$src/lean-toolchain" "$work/"
for f in PriceKernelBase PriceKernelRowBase PriceKernelPartitions PriceKernelMinimum PriceKernelPairBalance PriceKernelUnsorted PriceKernelFloors01 PriceKernelFloors02 PriceKernelFloors03 PriceKernelFloors04 PriceKernelFloors05 PriceKernelFloors06 PriceKernelFloors07 PriceKernelFloors08 PriceKernel; do
  cp "$src/$f.lean" "$work/"
done
cd "$work"
export LEAN_PATH="$work"
LEAN="${LEAN:-lean}"
"$LEAN" --version
for f in PairPrices PriceKernelBase PriceKernelRowBase PriceKernelPartitions PriceKernelMinimum PriceKernelPairBalance PriceKernelUnsorted PriceKernelFloors01 PriceKernelFloors02 PriceKernelFloors03 PriceKernelFloors04 PriceKernelFloors05 PriceKernelFloors06 PriceKernelFloors07 PriceKernelFloors08 PriceKernel; do
  echo "=== $f.lean ==="
  "$LEAN" -o "$f.olean" "$f.lean"
done
