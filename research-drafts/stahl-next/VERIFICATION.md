# Verification record — 23 December 2026, second edition

All 18 continuation source files are exact copies from Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00`. The sibling dependency files remain the exact previous public blobs. See SOURCE-BLOBS.tsv and SHA256SUMS.

## Fresh independent finite computation replay

From this draft directory:
```sh
sha256sum -c SHA256SUMS
cd stahl-next
python3 -B five.py > five.replayed && cmp five.txt five.replayed
python3 -B four.py > four.replayed && cmp four.txt four.replayed
python3 -B neighborhoods.py
python3 -B check_radius.py
python3 -B radius_core.py
python3 -B triangle_radius.py
```

All six scripts passed on the transferred exact source/input bytes. five.py and four.py matched their original outputs byte-for-byte. The five-subset checker verified 713 positive separating margins, no remaining residue-three tests, and the narrowed residue-four first-failure frontier 12–42. All additional outputs are reproduced in REPLAY.txt.

The written theorem uses the stated structural and extremal results and the exact recursion; the finite computation is not a full proof audit. Batch.lean proves the integer surplus and trimming implication under its explicit premises; the private research README records a successful Lean run. No fresh Lean replay or full combinatorial Lean formalization is asserted here. In particular, the graph incidence hypotheses and their finite recursion remain outside the lemma.
