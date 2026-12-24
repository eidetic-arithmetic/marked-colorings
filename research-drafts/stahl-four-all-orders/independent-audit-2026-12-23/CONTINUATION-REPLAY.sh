#!/usr/bin/env bash
# Reproduce new formal modules in dependency order. Use pinned Lean 4.36.0.
set -euo pipefail
HERE=$(cd "$(dirname "$0")" && pwd)
cd "$HERE"
: "${LEAN_BIN:?path to Lean 4.36 bin directory}"
export LEAN_PATH=.
bash CNFMoreReplay.sh "${1:-../certificates}"
for m in StarSeparation GroundReduction GroundNine GroundTen UpperDescent CNFMoreRelabel CNFMoreOrbit CNFMoreOrbitExtra CNFMoreOrbitException CNFMoreOrbitWeighted CNFMoreOrbitPairHole StructureCore StructureCoreMaximal StructureCorePairs StructureCoreThirtyFive StructureCoreSelection StructureCoreObstruction; do
  "$LEAN_BIN/lean" -o "$m.olean" "$m.lean"
done
LEAN="$LEAN_BIN/lean" sh PriceKernelReplay.sh
# Compile dependencies in this folder for the new graph proof modules.
for m in PairPrices PriceKernelBase PriceKernelRowBase PriceKernelPartitions PriceKernelMinimum PriceKernelPairBalance PriceKernelUnsorted; do
  "$LEAN_BIN/lean" -o "$m.olean" "$m.lean"
done
for m in HMCoreRepresentation HMCoreNonHM HMCoreCapacity HMCoreMasks HMCoreNumeric HMCoreSlack HMCoreDegrees HMCoreExact HMCoreEquality GroundTenAllParity GroundTenAllBridge GroundTenAllAssembly GraphCloneCore GraphCloneReduction GraphClonePrice GraphCloneSets GraphCloneMasks GraphCloneCharging GraphCloneAggregate RUPKernel RUPKernelLocal; do
  "$LEAN_BIN/lean" -o "$m.olean" "$m.lean"
done
# Actual generated RUP kernel steps: follow RUPKernelCheckpoint.md separately.
# Separate native acceptance check: bash replay_all.sh ../certificates
