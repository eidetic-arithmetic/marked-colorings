# Verification record — 23–24 December 2026, sixth edition

The third edition contained 23 continuation source files from Math `5f55c4b58c4c184373ffebab660592a9c71a0adb`. The fourth edition updates the guide and adds nine exact proof/checker files pinned to Math `111f0fc7c6839a2a9378f3f46237720e068086a6`; all other source bytes are unchanged. The sibling dependency files remain the exact previous public blobs. See SOURCE-BLOBS.tsv and SHA256SUMS. The second edition pinned to Math `b6bdffb0f13657ca668bdb71f3e35d6654f0da00` remains available at public commit `ebf55dabcc3c9766d1f227f15d34d8f1fa500fd3`.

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

## Fourth-edition independent check

From `stahl-next/`, run the following with Python assertions enabled:
```sh
for script in six.py seven.py eight.py common.py dominant.py trace_bound.py; do
  python3 -B "$script"
done
```
All six scripts completed with exit status zero on their exact source text, using the unchanged `triangle_radius.py` dependency. The six/seven/eight exception finite tables passed, the common-triple check covered 25 remaining cases, and the ten-point dominant-palette checker enumerated 6,127 maximal intersecting triple families in 15 permutation orbits and classified all equality pairs. The trace bound returned 17. See `REPLAY-FOURTH.txt`. The heuristic C++ search was not rerun; the source manuscript records the original runs and expressly disclaims optimality. These finite replay results are not a full audit of the new written proof or a Lean formalization.

A separate source-repository audit reproduced the earlier all-orders size-four six-checkpoint Lean compilation, all 26 native refutations, and the first full-input concrete kernel addition (not the full 8,146-addition refutation). Its public proof boundary remains unchanged in [the corresponding public checkpoint guide](../stahl-four-all-orders/independent-audit-2026-12-23/CONTINUATION.md).


## Fifth-edition independent check

The fifth edition updates four continuation source files and adds eleven new files (fifteen source changes total) pinned to Math `b3add2b10568814ef4824be327fc3ba8287d01ae`. The previous handoff is retained as a historical snapshot, not replaced by the new speculative handoff. Every source blob identity and SHA-256 is recorded in SOURCE-BLOBS.tsv; the public guides and the replay record are listed in SHA256SUMS. The earlier fourth edition is preserved at public commit `460285dbdd435d64e7993776c58b72a7761307eb`.

The full newly relevant finite chain passed independently on the exact source bytes with assertions enabled, including compilation of all five C++ programs with `g++ -O3 -march=native -std=c++17 -Wall -Wextra`. The deterministic orbit generator produced all 530 representatives, the nine-point flow check reproduced 74,906,915 pairs and 2,737 full flow tests, and the seven-exception test reproduced 50,228 tests and its 5 + 4 last cases. The three-layer check evaluated 1,720,774,656 cases with minimum 18. The two-pair test reproduced 3,150 profiles and 11,309,269 joint tests. The nonstar-double profile generator produced 240 representatives, the one-pair checker reproduced 379,239 labeled profiles and 4,922 survivors, and the independent requirement-search script excluded all 4,922. The shared-transversal script replayed 15,392 demand instances and the 15 + 22 fixed-data result. The six-trace obstruction regression and all its one-trace deletions passed, and the auxiliary trace bound returned 17. Raw results appear in [REPLAY-FIFTH.txt](REPLAY-FIFTH.txt).

Reproduce this computational chain from this draft directory (the independent replay ran the same commands separately):

```sh
sha256sum -c SHA256SUMS
cd stahl-next
bash replay27.sh
python3 -B layers.py
python3 -B trace_bound.py
```

These computations reproduce the finite ingredients of the new computer-assisted written proofs at orders nine and ten; they are not a full independent review of the reductions or imported extremal results. The marked nine-point theorem uses the asserted unmarked nine-point result, the Hilton–Milner equality classification and Kruskal–Katona shadow bound. The ten-point proof uses the Frankl–Wang capacity theorem with its hypotheses as stated in the source. No fresh Lean replay, no new heuristic search, and no claim of general marked ten-point or higher-order optimality are made.


## Sixth-edition verification (Math `46c4f042cd00262b4f3dc8b54374d1dc7070201f`)

This edition adds 33 new files (including four exact gzip certificates) and updates eight exact source files. The previous `HANDOFF.md` stays as a historical snapshot. All 41 changed/new source and certificate blobs have exact Git identities and independently computed byte lengths and SHA-256 values. The maps in SOURCE-BLOBS.tsv and SHA256SUMS preserve older source identities and use the new pin only where files changed. The fifth public edition at `48339cdc7afed465192872dba191c8cf52b32dc2` is preserved.

Fresh independent replays on these exact bytes, with assertions enabled:

- `five.py` matched `five.txt` byte-for-byte: 744 certified profiles, residue three empty, residue four first failures 13–38. `forty.py`, `pair_approximation.py`, `thirtynine.py` and `trace_bound.py` passed separately.
- `marked_small.cpp` compiled with GNU C++17, `-O3 -march=native -Wall -Wextra`. It recreated all reported nine/ten large-family counts and completed the 24 + 28,168 nine-point and 480,497 + 1,024,300 ten-point last-color tests. The projection bound 93 was reproduced.
- `local_thirteen.py` and `three_thirteen.py` checked all four compressed certificates without a solver. Both two-mark branches and both three-mark branches derive the empty clause. The exact input/addition counts are 23,803/1,443; 38,901/2,998; 9,907/1,612; 15,229/2,308.

The [matching-cube](stahl-next/matching-cube.md) and [four-loss](stahl-next/cube-loss.md) arguments are written Fourier/combinatorial proofs rather than computation. They have not undergone an independent full mathematical review on this turn. Similarly the eleven-point checks below test finite ingredients, not all imported extremal results and proof reductions. Historical source-reported computations remain separate from fresh replays. The new size-four and size-five theorems do not have whole-proof Lean certification.

Replay commands (after checking the checksum file):

```sh
cd stahl-next
python3 -B five.py | diff - five.txt
for script in forty.py pair_approximation.py thirtynine.py trace_bound.py local_thirteen.py three_thirteen.py; do
  python3 -B "$script"
done
bash replay27.sh
bash replay11.sh
```

The previous fifth-edition replay already independently checked the unmarked nine/ten C++ chain. It is not repeated in the sixth run; the new marked-small program and new local certificates were separately run as above. All earlier recorded scopes remain valid. Fresh logs are in [REPLAY-SIXTH.txt](REPLAY-SIXTH.txt).

### Eleven-point fresh replay boundary

All four new C++ programs compiled with assertions enabled. The independent `check_two.cpp` exhaustive comparison passed 248,832 labeled graph/list instances with six deletion budgets each; `large_eleven.py` reproduced 1,913 and 3,683 closed states and 284 primary links. The `eleven.cpp` run completed: 50,261 placements, 818 exclusions on nine points, 49,443 residual graphs, 54,687,185 search nodes, none feasible; all 17 pair cases and the 2,334-pair projection test also reproduced. The larger `signed_eleven.cpp` run was still incomplete at this edition checkpoint (first row returned 1, 5, 706, 4 nodes and zero final price tests). `one_eleven.cpp` compiled but had not yet been independently executed at this checkpoint. Their full source-reported replays and counts are in [signed-eleven.md](stahl-next/signed-eleven.md) and [one-eleven.md](stahl-next/one-eleven.md); these are copied as research-draft claims, not freshly verified outputs. No failure was reported among the completed fresh checks.
