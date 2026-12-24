# Verification record — 23–24 December 2026, third edition

All 23 continuation source files are exact copies from Math `5f55c4b58c4c184373ffebab660592a9c71a0adb`. The sibling dependency files remain the exact previous public blobs. See SOURCE-BLOBS.tsv and SHA256SUMS. The second edition pinned to Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00` remains available at public commit `ebf55dabcc3c9766d1f227f15d34d8f1fa500fd3`.

## Fresh independent finite computation replay

From this draft directory:
```sh
sha256sum -c SHA256SUMS
cd stahl-next
set -eo pipefail
python3 -B five.py | diff - five.txt
python3 -B four.py | diff - four.txt
for script in neighborhoods.py check_radius.py radius_core.py pinned.py endpoints.py triangle_radius.py cycle_five.py; do
  python3 -B "$script"
done
```

All nine scripts passed on the exact continuation sources and unchanged sibling dependencies, with assertions enabled. Both five.py and four.py matched the archived output byte-for-byte. The five-subset checker verified 722 certified profiles, no remaining residue-three tests, and the narrowed residue-four first-failure frontier 12–40. The five-loss cycle checker independently replays all six finite counts. The nine intermediate pinned profiles are eliminated by the endpoint checker with strictly positive margins 3, 25, 17, 7, 9, 25, 31, 19 and 35; these are the final order-19 exclusions, not an exact distance calculation on smaller orders. Additional output is reproduced in REPLAY.txt.

The written theorems use the stated structural and extremal results and exact recursion; these finite computations are not a full proof audit. Batch.lean proves the integer surplus and trimming implication under its explicit premises; the original source guide gives the lemma's verification scope. No fresh Lean replay or full combinatorial Lean formalization is asserted here. In particular, the graph incidence hypotheses and finite recursion remain outside the lemma. The earlier independent size-four audit concerns the earlier all-orders unperturbed formula, not the new five-loss theorem.
