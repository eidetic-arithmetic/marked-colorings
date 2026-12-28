# Verification update — 28 December 2026 UTC (02:42 source)

The dated source snapshot is `60400a70c04b884dabd0b4114d6925f041e2684a`; the original public edition at `f096e87fa149d72b62e20b52ae3f11c22c6cc76b` remains accessible. [Rank-Five-Audit](stahl-next/Rank-Five-Audit.md) records the source investigators' complete computer-assisted proof reconstruction through `402650484`, with two order-fifteen repairs and all seven original, three bridge and four supplemental replay groups successful. The independent source-reported RUP checker verified 27 archived streams (1,311,231 input clauses and 224,228 additions) and 1,041 regenerated formula streams (186,240,668 input clauses and 6,797,317 additions); 892 explicit empty clauses, one immediate input contradiction, and 148 conditional streams with 3,279 activation conflicts. The source reports the 1,273-orbit ten-loss enumeration, 206,640 protected-deletion tests, and 248,535 orientation regression configurations as successful.

In this publication pass the 1,041 distinct fingerprint records were independently parsed and summed, confirming the clause/addition counts and activation totals above; the complete fingerprint file SHA-256 is `a85cd3e1eebc09ccb019cdc9295036e87f4221eccaaa95f9898c19ee2e0a5e99`. The eleven original archived-certificate legality scripts match the current source Git blobs. The largest archived certificate remains split into the two exact byte pieces described in [SPLIT-FIXTURES.md](SPLIT-FIXTURES.md). Their public Git blobs match the transport manifest. No fresh SAT, numerical checker, or Lean run was performed during this publication sync. The source investigators' proof-level audit is distinct from the present checksum and manifest verification, and external specialist review is still desirable. The theorem concerns five-subsets, all orders and folds, including nonnegative integral point markings; unrestricted Stahl is open.

## Reproduce the source checks

Use a disposable checkout with Python 3.12, NumPy, `python-sat==1.9.dev27`, Bash and C++17 compiler. Source commands use the optional `leancap-run` resource queue; plain Bash/Python commands work without that private queue wrapper. From this draft directory verify `sha256sum -c SHA256SUMS` first, then [reassemble the split certificate](SPLIT-FIXTURES.md). The new archive driver globs `*.txt.*`, so move the two transport parts out of the certificate directory after reassembly and checksum verification (in the disposable checkout only), before running:

```sh
cd stahl-next
mkdir -p /tmp/stahl-parts
mv local-certificates/three-fourteen-43.txt.xz.part0[01] /tmp/stahl-parts/
bash replay-rank-five.sh
bash replay-rank-five-supplement.sh
bash replay-rank-five-bridges.sh
python3 -B rank_five_frontier.py
python3 -B comparison_orientations.py
python3 -B rank-five-audit/test-rup.py
python3 -B rank-five-audit/archived-rup.py
python3 -B rank-five-audit/replay-rup.py --fingerprints > /tmp/stahl-fingerprints.tsv
awk -F '\t' 'NF == 11' /tmp/stahl-fingerprints.tsv | diff -u rank-five-audit/fingerprints.tsv -
```

Fingerprints can depend on solver and clause ordering; a differing fingerprint is not itself a failed propagation proof. The source report explains the mathematical reduction obligations separate from SAT validity. Exact originals of the five presentation-edited notes are preserved under [source-snapshots/rank-five-complete-2026-12-28/](source-snapshots/rank-five-complete-2026-12-28/); all source and presentation identities are in the [edition map](RANK-FIVE-EDITION-2026-12-28-COMPLETE.tsv).

---

# Verification — 28 December 2026 UTC (00:38 source)

Five scoped source files from `52a99edf0b9691afa05540c1785fdddbbfa2d29b`, inspected at `55fb20610cce520c7b7141df00b94623eafa17eb`: two exact Bash runners and three Markdown notes. The three note originals are also preserved under `source-snapshots/rank-five-audit-2026-12-28/`; the active replay and supplement have only the author byline added, and the active audit redirects two links to the already published size-four audit. [Edition mapping](RANK-FIVE-EDITION.tsv) preserves both original and presented identities. The authors are Jason Gray and Nick Etz, with existing AI acknowledgment unchanged.

The 60 direct new-runner check targets match Git blobs at this source snapshot; 28 additional statically identified local helper/header files and one explicit data file (`order28.txt`) also match. No new numerical script was executed in this publication pass. The source reports exact 236-line arithmetic agreement and 1,273 ten-loss orbits, 606,828,866 nodes, 195,879 sums and 126,042,743 allocations. Historical seven-group results (225 nonempty final refutations, 91,636 checked additions) remain source-reported. Further runs and written completeness checks are in progress. This is neither a new proof of full Stahl nor end-to-end Lean verification.

# Verification — 27 December 2026 UTC (13:26 source)

21 changed notes and checkers were selected from Math `52a29c14fca93c0aeaef5ff135ef8358aecc6e00`. All 21 Git blob identities matched exact UTF-8 source bytes after upload. All 17 new mathematical notes carry both Jason Gray and Nick Etz on the first page/heading; existing author acknowledgments are preserved. The 26 direct supporting-file dependencies (including shift_graph.hpp) match the source pin or their recorded public credit-only editions. Private handoffs and navigation journals were not exported. Earlier public versions remain pinned.

Direct JavaScript adaptations of the three finite diagnostic scripts passed: 1,631 admissible ordered edges and 141 boundaries; 4,395 cube maps; three explicit polygon cell count checks with Euler characteristics 180, 20,160 and 13,860. See [transcript](REPLAY-FORTY-NINTH.txt). This is not a fresh original Python, C++ or SAT replay, independent full proof audit, or Lean certification. The earlier five-subset theorem proof source is unchanged.

# Verification — 27 December 2026 UTC (12:42 source)

78 mathematical notes and checkers were selected from Math `4c989cf17f095dfa4f5caf850b7fc9fbb03e8486`. Each exact UTF-8 byte stream was hashed independently (SHA-256 and Git blob SHA-1 including the Git blob framing). All source IDs matched the connector and all uploaded objects matched those IDs. The new mathematical notes already credit both Jason Gray and Nick Etz; no credit-only derivative was needed. The earlier credit-only Seven-Point-Traces edition is preserved at the preceding public commit; the replacement includes actual new source mathematics and both authors' names. Internal handoff and private staging/tripling sources were intentionally omitted.

Six fresh, assertion-enabled diagnostics passed: four_incidence (4 fixtures), merged_pair (65,536 traces, 121 graphs), ordered_faces (259 maps and 1,607,058 pairs), tree_polygons (120 and 5,040 arcs), tree_radius_orders (105 matching values in the finite sample), tree_radius_signs (3, 15, 105, and 945 matching values plus three explicit rank-six words). [Transcript](REPLAY-FORTY-EIGHTH.txt). These are not a replay of the expensive C++ or SAT jobs, an enumeration of all four-price incidence data, a Lean run, or an independent full proof audit. The five-subset theorem's source is unchanged.

# Verification — 27 December 2026 UTC (10:42 source)

82 scoped source files retrieved at pinned Math snapshot `528505190a3273b96715814a7986933d5d4a7eae`. Original Git blob identity, source SHA-256 and byte counts are recorded. Public blobs are exact source identities except for documented attribution-only Markdown header additions. Source-reported finite replay counts are reproduced in the guide; no fresh exhaustive replay, Lean check or full independent mathematical audit is claimed. Prior editions remain in Git history.

# Verification — 27 December 2026 UTC (08:31 source)

76 original files fetched from pinned Math source `b71a940e35119edcd0ad578a45dc7c83e4923d1b`; source Git blob IDs, byte lengths and SHA-256 hashes recorded. Unaltered destinations match exact source blob identity; separate credit-only Markdown hashes recorded. Direct note/checker references resolve within combined public inventory. Earlier editions remain in Git history. Computer-assisted claims are source-reported; no fresh exhaustive search, proof audit, Lean or LaTeX replay asserted.

# Verification — 27 December 2026 UTC (06:42 source)

79 original files fetched from the exact Math snapshot `25748f58a23ec076830c06a9d3981af0fd1a87bb`; source Git blob IDs, byte lengths and SHA-256 hashes recorded. Unaltered destinations match source blob identity; byline-only Markdown editions have separate current Git blob IDs and SHA-256 hashes. Earlier public credit and source editions are preserved. Direct relative mathematical-note/checker references among the new notes resolve against the combined inventory. The computer-assisted statements are source-reported, not a fresh exhaustive search or independent mathematical audit in this sync; no new Lean, LaTeX, or full numerical replay claimed.

# Verification — 27 December 2026 UTC (04:42 source)

74 exact pinned source files added or replaced from `efda039a7376c42c8fdf0dda249317fec3a9b50c`. Each source/destination Git blob identity and decoded byte length is checked; SHA-256 manifests regenerated. Earlier public editions stay in Git history. The source reports all slack/equality tests for 57, the completed three-pass 82 exclusion, and the independent 3,2 / 4,1 opposite-class correction replays (56,061 and 1,051,468 RUP inferences). The single combined 82 replay remains in progress. No fresh exhaustive search, proof audit, Lean or manuscript replay was performed in this transfer. Read the exact notes and all prerequisite assumptions.

## Previous verification record (historical)

# Verification — 27 December 2026 UTC (02:42 source)

70 exact pinned original files transferred; source and destination Git blob SHA-1 values agreed for every file and each decoded byte length was checked. SHA-256 checksums generated from those exact bytes. No original verification script, full numerical computation, manuscript rebuild, proof audit, or Lean replay was newly executed in this sync. The earlier source-reported and fresh replays below remain historical; their scope is unchanged by this continuation.

# Verification — forty-second public edition

All 28 new/updated original files are Git-blob identical to the pinned source; their SHA-256 and byte counts were calculated. Direct relative note/checker dependencies in the new sources exist in the combined public inventory. The 54 exclusion source reports 58,602,180 main multisets tried across the three omission cases (10,003,396 + 5,095,376 + 43,503,408); all eligible final lists excluded. The 23 five-pattern odd-walk checks and the flag-cap/partial-curl RUP checks are source-reported, not freshly regenerated here. No full analytic, Lean, or computational audit asserted. Original previous edition and prior source guides preserved in Git.

## Prior verification records (historical)

# Verification — forty-first edition, 26 December 2026 UTC

63 original mathematical files copied byte-for-byte from `c62421d15504911ab283a642d1d94f666f5d3b1d`, with each destination Git blob SHA-1 identical to the source and independently computed SHA-256/size recorded in SOURCE-BLOBS.tsv. Direct relative links among the new individual proof notes and checker dependencies resolve in the combined public inventory. The source README/HANDOFF retain historic links beyond this collection, not an assertion of copying all private dependencies. Earlier published editions remain in Git history.

Source-reported exact checks: both Twelve-At-53 sign replays (slack 12,400 orbits; equality 33,888; final eligible lists 210 and 1,399, zero survivors); full Eighteen-On-Cube charge-18 enumeration (410,920,755 base assignments, zero unresolved cases), Four-Walks all 45 four-axis classes, Five-Axes 12,150 orbits to 892 to 23 with 848 integer tables and exact output comparison, Curl-Pressure four RUP cases (334031, 519334, 359300, 247199 inferences), Winding-Rows 19,115,884 positive-cost assignments. The earlier exact table file cube_prices.txt and four_axes.py are identical to the current source. Source-reported counts are not a new independent computational replay; no full written proof or Lean audit claimed. Reproduction commands and precise hypotheses appear in individual notes.

## Earlier verification (historical)

# Verification — fortieth edition, 26 December 2026 UTC

Seventy-nine mathematical source/checker/data files newly included or changed at source `720b58f06531e043173edf2e2488b271d00bea23`; exact Git blob, byte count and SHA-256 verified. Direct same-directory Markdown file links and quoted C++ includes resolve in the combined inventory. Fresh replay of original matching_periods.py, assertions enabled, passed at ranks 1 through 256 (doubled periods at 2,6,14,30,62,126,254).

Twelve-Deficits.md reports passed full equality and slack runs at deadf4741 (33,888 equality orbits, 3,931 payment lists at the final test, and 12,400 slack orbits). Four-Axes.md reports verified 40/45 certificates; Cube-Prices.md reports a finite trial of 1,200,001 assignments with no unresolved cases, but the full restarted PROVE_79 replay has not completed. These are source-reported runs, not fresh independent replays. No full written-proof or Lean audit is claimed.

## Previous verification (historical)

# Verification — thirty-ninth edition, 26 December 2026 UTC

49 new or changed exact mathematical originals match pinned source Git blob identities, byte counts and independently computed SHA-256 values. All direct relative Markdown file links resolve in the combined public source inventory. The original 17-charge enumeration and exact C++ checker are included; the source reports all assertions passed, including 85,014,496 depth-zero checks. No fresh replay of that large enumeration or full written proof audit is claimed here. The logarithmic asymptotic bounds require independent mathematical review.

## Previous verification (historical)

55 new/changed original mathematical files matched pinned Git blob identities and independently computed SHA-256 values. A fresh exact integer translation of matching48.py confirms all three layer retention and omission counts, 600 sites, 16 orbits, and ratio 12/5 on every orbit. Fresh exact rational translation of thirteen_signs.py confirms all 169 central comparisons and maximum 28505/56628, with final strict inequality. These are targeted translations, not new exhaustive C++ replays. Source-reported 2,615,062 lists in the rank-twelve proof and 2,556,550 in the thirteen-sign replay remain source-reported. Source reports the centered comparison's finite steps, 200,704 elementary step pairs and 27,783 square bounds; the asymptotic proof itself was not independently audited. No new full written, Lean, SAT, or C++ audit. See exact original checkers in the package.

## Earlier verification

# Verification — thirty-seventh edition, 26 December 2026 UTC

38 changed/new exact mathematical originals verified against the pinned Math Git blob identities and SHA-256 values. Fresh independent JavaScript integer translations of the histogram calculation in twenty_points.py reproduced 1,771 rows, 1,689 retained and the maximum numerator 3,267,264; the check_cuts portion of grid_neighborhoods.py passed all 260 admissible paired count profiles. These are targeted translations, not full runs of the original scripts. A fresh independent exact-integer JavaScript translation of three_exchanges.cpp also enumerated all 524,288 color patterns and reproduced least slack zero and 46 tight patterns. Other C++ replay counts remain source-reported, including the route tests and the 17,109,811 marked four-cubes in the four/five-exchange notes. The full rank-five replay record from edition 36 is unchanged. No fresh exhaustive C++, SAT, Lean, or independent written proof review. The near-diagonal cases have specific orders; the remaining general higher-uniformity theorem is open.

## Historical verification

# Verification — thirty-sixth edition, 26 December 2026 UTC

Forty changed/new exact mathematical originals verified with pinned Git blob identity and computed SHA-256. The source replay record at 8839afc2e8440f0edb03029679138f9fe4bb59cc reports all seven entries in the rank-five wrapper passed at d6f2d128e45cd6d4a1cb854dee69989aa07df851, 236 lines of arithmetic, 225 nonempty refutations and 91,636 checked additions, plus alternative bound 9,761 against 9,768. The exact updated Rank-Five-Replay.md source records a subsequent checked run at 26b933bea with all stages passed. These are source-reported replays, not fresh full replay or independent mathematical review. Later source reports 14,550,710 assignments and 3,673 further branches in Cube-Extension and 19,308 block tests/106 types in Overlapping-Triples; no new C++ replay claimed. The structural first-failure proof and additional rank estimates remain written arguments. No rank-six closure or fresh Lean audit.

## Earlier verification records (historical)

# Verification — thirty-fifth edition, 26 December 2026 UTC

22 exact original mathematical notes and source checkers, Git SHA-1 and SHA-256 verified. Fresh exact assertion-enabled `six_three_growth.py` replay: four growth thresholds (b=7,6,5,4); the exceptional thirteen-point screen contains 422 profiles before overlap, leaving exactly (1,2,0,0,0,0,8). The revised four-role and whole-complement programs, prior finite suite, and full mathematical deductions were not freshly replayed or independently audited; see the preceding guide and exact replay entry points. The private source reports 21 representative whole complements, ten direct exclusions, and 30,176,089 recursive calls on eleven exact bipartiteness tests. These numerical checks do not verify the written structural reductions. 

## Earlier verification records (historical)

# Verification record — thirty-fourth edition, 26 December 2026 UTC

42 changed/new mathematical source files were fetched from the pinned Math checkpoint, checked against the private Git blob SHA-1, and re-created with identical public Git object identities and SHA-256 values. The new proof's fifteen-profile partition and direct file links were checked against the public file inventory, including the existing rank-four dependencies. The source [replay guide](stahl-next/Rank-Five-Replay.md) records 225 refutations, 91,636 reverse-unit-propagation additions, ten selections and ten cycle schedules. These are source-reported results; the transfer did not rerun the complete arithmetic, SAT, or C++ suite and is not an independent mathematical audit or a Lean certification. The two last-profile routes share the preceding structural reductions, which require independent review.

## Earlier verification records (historical)

# Verification record — thirty-third edition, 26 December 2026 UTC

74 exact changed/new Math originals, SHA identities and SHA-256 recorded. Fresh Python assertions reproduced ordered parity (3,372 cases), row cones, 5,525 marked partitions with 44 middle cases followed by the complete all-cover test eliminating every partition, 9,132 matching certificates at order thirteen, 699 matching certificates and 19 payment configurations at fourteen, and the 10,690 residual patterns with 212 remaining. The last three are targeted tests of the source functions on the explicit manuscript profile lists. This is not a fresh complete replay of the proof-generating reductions, full SAT checks, full written-proof audit or Lean certification. See [replay](REPLAY-THIRTY-THIRD.txt). The exact written research proofs settle every fold and arbitrary integer point weights at 16, 17, 18; seven joint sufficient tests at orders 19–25 remain open.

## Earlier verification records (historical)

# Verification record — thirty-second edition, 26 December 2026 UTC

Thirty exact original files and source identity checks. A fresh independent integer JavaScript translation of the spectral recurrence and budget optimization in `exterior_spectrum.py` reproduces the deletion ceiling 111; it also checks the size cascade and monotonicity bounds in the underlying arithmetic functions. This is not a replay of the original Python/SAT harness, nor a check of the combinatorial reduction or its hypotheses. The 7,886 source-reported systems, longer SAT checks and full Lean audit were not rerun. See [replay receipt](REPLAY-THIRTY-SECOND.txt). Six unit marks at sixteen are now excluded under the stated minimum first-failure hypotheses, leaving five units and the eleven-point overlap profile; ten sufficient tests remain.

## Earlier verification records (historical)

# Verification record — thirty-first edition, 26 December 2026 UTC

Exact source identities and SHA-256 hashes checked against the pinned source. A fresh independent integer/BigInt coverage replay of the 4,880 row order-26 fixture finds no missing rectangles (102,671 necessary edge/excess pairs, 1,603 edge+profile combinations); it does not replay the price optimization. The source's integrated 961-profile run and 1,069,520/10^7 smallest margin are reported as such. The original finite trace-audit logs and checkers are preserved without rerunning their complete searches. No fresh Lean, full C++/SAT or full written-proof audit. The earlier greedy trace-selection implication is INVALID; the new independent audit and uniform matching completion are the repair, as described in the guide. Only the ten sufficient tests listed in the guide remain open.

[Replay receipt](REPLAY-THIRTY-FIRST.txt).

## Earlier verification records (historical)

## Thirtieth-edition checks (26 December UTC)

Fresh interval-coverage check for order 27 and original Python exact tests are recorded in [REPLAY-THIRTIETH.txt](REPLAY-THIRTIETH.txt). Source-reported 3,014 price-margin rows and 946 integrated profiles are distinguished from the independent coverage and two fresh checker runs. The current Math snapshot is pinned in SOURCE-BLOBS.tsv. No full independent written proof or Lean audit. Eleven sufficient fold-11 tests (16–26) remain.

## Twenty-ninth-edition checks (26 December UTC)

The updated proofs correct the marked all-point charge, retain the exact rank-four one- and two-saving theorems, and supply the higher-saving formula. The new size-gap argument and trace-selection repair are important structural improvements at sixteen; the coupled 222 lower-incidence bound remains conditional on the preferred six-unit saving at 27. No whole additional order is excluded.

Fresh assertion-enabled Python 3.12 checks executed the exact pinned code bytes using an in-memory import loader, because this run's computer allowed read-only files. The nine unchanged supporting imports were compared against their public blob identities; changed imports are in the exact source manifest. No source was edited to make the tests pass. For ordinary reproduction, from `research-drafts/stahl-next/stahl-next/` run `python3 -B` on `trace_selection.py`, `lower16_cores.py`, `diagonal_loss.py`, `lower16_five.py`, `verification_december26.py`, `multiple_loss.py`, `radius_core.py`, and `two_savings.py`. For the preliminary checker in the root `proof-discovery/` directory set `PYTHONPATH` to the public `research-drafts/stahl-next/stahl-next/` directory (its own source-specific import path uses the original Math tree). The older note's original research paths refer to the corresponding files in the public continuation guide, not to a second repository checkout. See the fresh [replay log](REPLAY-TWENTY-NINTH.txt). The large C++ replay (`replay-marked-radius.sh`, `three_loss.cpp`) and cumulative integrated 931-profile check were not rerun in this release. No Lean or complete written-proof audit is claimed.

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

## Seventh-edition verification (Math `e5a498adf2510bcc9871ce90a02df2e2d68354e7`)

The seventh edition adds 38 new source/fixture files and updates 15 exact source files (53 changed source blobs in total). The previous handoff remains a historical snapshot. All changed source and fixture Git blob IDs and SHA-256 hashes were checked against their exact private source; the six new compressed certificates were also fetched back from the public Git objects independently and matched in both SHA-256 and Git blob identity. All older source rows remain unchanged. The sixth public edition at `b79de8bdd1d6edbeac3f8161dac8633172709dd1` remains available.

Fresh independent exact checks with assertions enabled:

- `five.py` matched the new `five.txt` byte-for-byte: 782 profiles and empty residue-three table, remaining first-failure orders 14–36. This replay includes the six-profile reduction and thirteen-point exception counts 1,204, 5,927, 20,814 and 26,034, and all reported integer pair-purchase/crossing margins at orders 37–42. No independent re-derivation of every written reduction is claimed.
- `square_cube.py`, `seven_fourteen.py`, and `one_fourteen.py` replayed all six new gzip clause certificates with the exact source checkers, without relying on their producing solver. Every branch reached the empty clause. Counts (inputs/additions): 8,149/4,434, 5,307/1,032, 7,685/2,744; 75,672/7,919; 79,453/8,310; 83,857/7,130. Both earlier thirteen-point local proofs and their prior certificates remain unchanged.
- `radius_core.py`, `neighborhood_price.py`, `retained_pairs.py` and `two_savings.py` passed. The neighborhood test improved the final marked lower bound to 361 against upper 351; the restricted pair-gap checks passed at orders 9–13 and the ten affine gap expressions were reproduced. The two-saving exact checker reproduced each price bound and overlap table, including orders 10–17.
- `three_loss.py` and `three_loss.cpp` completed their exact chain. The C++ program compiled with GNU C++17, `-O3 -march=native -Wall -Wextra`. It reproduced the 251, 352, 378, 343, 346 configuration counts at orders 10–14 and all 60 last-color exclusions. The original source retains its written reduction from arbitrary order/mass and the explicit constrained-minimum qualification.

These are finite replays, not an independent specialist review of the imported extremal results and all proof reductions. No whole new Lean proof is claimed. The earlier source-reported and fresh computation scopes remain separate. See [REPLAY-SEVENTH.txt](REPLAY-SEVENTH.txt) for raw outputs.

Replay from this directory (check SHA256SUMS first):

```sh
cd stahl-next
python3 -B five.py | diff - five.txt
for f in square_cube.py seven_fourteen.py one_fourteen.py radius_core.py neighborhood_price.py retained_pairs.py two_savings.py; do python3 -B "$f"; done
bash replay-three.sh
bash replay27.sh
bash replay11.sh
```

### Larger C++ checks and limits

The new `restore_eleven.cpp` compiled and completed independently on a freshly generated eleven-point catalogue: 1,913/3,683 closed states, 284 primary links; 10,345 final pair placements, 6 feasible two-color states, 42,014,811 calls, 17,578 third candidates, 14 relaxed cases, 9 single restorations and 24 double tests. The complete double-restoration branch passed. The updated `one_eleven.cpp` and `signed_eleven.cpp` compiled but their full placement replays (including the new zero/one-removal search) were not freshly run in this edition. The `marked_small.cpp boundary` strengthened nonstar calculation compiled and reproduced its first branch (9,417 terminal rows, 542 subground exclusions, 432,003 last-color tests), then reached the 90-second execution limit before its second branch completed. That is an unfinished replay, not a failed mathematical check. The earlier ordinary marked nine/ten program replay was recorded in the sixth edition; the revised full program was not rerun here. The source-reported exact counts in [two-eleven.md](stahl-next/two-eleven.md) and [nonstar-ten.md](stahl-next/nonstar-ten.md) supply the remaining draft claims and must not be mistaken for completed independent replays. No actual assertion failure occurred in these fresh checks.

## Eighth-edition verification (Math `bc768749efa834cb8cc56cf73454da0acbcd8457`)

The eighth edition includes 65 new or updated exact source and fixture blobs. Each included file was independently checked for byte count, Git blob SHA-1 and SHA-256 against the pinned source. The earlier handoff and earlier edition remain available. No complete new Lean or independent written-proof verification is asserted.

The exact chain-eleven certificate (22585 inputs / 2354 additions) and the first three two-fourteen certificates (23860/1094, 64871/8385, 101956/8527) were independently replayed to empty clause with assertions enabled. In the historical eighth edition the fourth two-fourteen fixture was **not included**: the connector failed to transfer the 11,889,336-byte xz blob (Git SHA-1 `38020efc0f1142222ed9310430c4267a29c0fada`); the normal private repository Git credential check also failed. Thus case four's reported 226536 inputs / 38859 additions remain source-reported only. That historical draft was not a self-contained proof package for that theorem. Its old replay covered only the available branches. The ninth edition below resolves this missing fixture. Historical commands:

```sh
cd stahl-next
python3 -B chain_eleven.py
python3 -B -c 'from local_thirteen import verify; from two_fourteen import inputs; [verify("two-fourteen-"+str(i), inputs(i)) for i in range(1,4)]'
```

The cross-four finite witness enumeration and hexagon calculation completed; the latter finds ten missing cube edges and whole-ground lower bound 42 in the unmarked setting. The independent-gain triple calculations reproduced maximum cross sums 48,55,62,69 on orders 10–13. The full five.py, crossing/layers and independent-gain C++ chains had not completed at this snapshot's verification cutoff. The larger restored-center and two-unit-loss chains were not freshly rerun. Their exact sources and original reported results are included, not freshly confirmed. See [REPLAY-EIGHTH.txt](REPLAY-EIGHTH.txt). No assertion failure was seen in the completed checks. The unproved global distance 27 and rank-five last residue remain explicitly open.


## Ninth-edition verification (Math `731d6799238ce9200c9ef36699f79dbd593d4e6e`)

49 source files changed or newly became available. 48 are included as Git-identical source blobs (including the exact two-fourteen case-4 fixture); the remaining original, three-fourteen case 43, is included as two exact byte parts. Those are derived artifacts identified in [SPLIT-FIXTURES.md](SPLIT-FIXTURES.md), with original full byte length, blob identity and SHA-256 stated separately. All public source blobs have matching SHA-1 and SHA-256; `SHA256SUMS` lists the parts and the public reader guides as well. The older public edition is pinned above.

A fresh independent replay checked two-fourteen case 4: 226,536 inputs, 38,859 additions, empty clause; three-fourteen case 43: 135,288 inputs, 48,975 additions, empty clause. The latter used the exact complete original before splitting. The independent prerequisite run completed both local-thirteen branches (23,803/1,443 and 38,901/2,998), chain-eleven (22,585/2,354), the seven-traces 21-system C++ test, and six-triples (148,873 rows). Earlier two-fourteen cases 1–3 were checked in the eighth edition against the same fixture/checker bytes. See [REPLAY-NINTH.txt](REPLAY-NINTH.txt). A later fresh independent public replay checked every one of the nine refutations; see the receipt below. Large retained-search runs remain source-reported.

To reproduce all refutations, first verify `sha256sum -c SHA256SUMS` in the draft directory and follow the [reassembly instruction](SPLIT-FIXTURES.md); then from `stahl-next/` (Python assertions enabled):

```sh
python3 -B local_thirteen.py
python3 -B chain_eleven.py
bash replay-seven-traces.sh
python3 -B six_triples.py
python3 -B two_fourteen.py
python3 -B three_fourteen.py
python3 -B palette_growth.py
bash replay-five-losses.sh
```

These are finite ingredients of written research-draft arguments; they do not replace an audit of the structural reductions, cited extremal results or the new signed-face parity argument. No complete Lean verification is claimed. The remaining last residue and sharp single-saving distance are open.


## Ninth-edition extension (Math `ee1e016fc3357e36bd9ee1ba35bb594c18ab3206`)

The separate [three-mark theorem](stahl-next/three-marks.md) and six updated source files are included exactly; the initial ninth edition at `4390bd102e709424fd6c2d8a5e9fc53643979aa5` remains available. This is a written signed-face proof asserting price $n-8+W$ for support at most three for every order, including smaller cases through core counting. It does not require the earlier smaller-order three-mark, two-mark or one-mark results. The updated five.py removes all residual profiles with support at most three; the exact source output still gives 782 certified profiles, no residue-three tests, and sufficient last-residue folds 26 at orders 14–22 and 21 at orders 23–36. The six-case palette-growth calculation was freshly rerun, matching all six table rows and the silent new margin-114 assertion. The frontier is first failure with at least four distinct marks, not a complete size-five solution. No independent proof audit or full new Lean replay is asserted.


### Fresh public replay of all nine refutations

At public commit `7df56156331e289d1d42a07b466ac4048c320754`, every compressed fixture or byte part and checker was downloaded from the public repository and SHA-256 checked against its manifest. The reconstructed case-43 file matched the stated 14,009,448 bytes, complete SHA-256 and Git blob identity. The original `verify` code ran with Python assertions enabled and the exact input-checker modules, using in-memory file streams solely to accommodate a read-only execution environment. The four two-fourteen and five three-fourteen refutations all reached the empty clause. The earlier prerequisite chain was independently checked at the pinned original source. Full output in [REPLAY-NINTH.txt](REPLAY-NINTH.txt). This is a fresh finite-computation replay, not a complete independent written-proof audit.


## Tenth-edition update (24 December)

The [latest retained-search argument](stahl-next/retained-search.md) at Math `1670c6d9926e41591403fee26ed101c16c71ab47` excludes the remaining marked thirteen-point retained row using the twelve-point one-mark bound. Twelve changed source blobs are exact Git identities, including three new four-mark mathematical notes, and all other previously distributed source/fixture bytes remain unchanged. The source reports 107,515,597 final prefixes and 271 graphs with no survivor for `12 10`; for `13 10` the five prefix counts are 8 / 1,181 / 87,764 / 1,383,505 / 939, with zero graphs and survivors. These are the source-reported counts, not a fresh completed replay. The unmarked retained row `13 00` remains open. This does not solve the universal 27-loss question.

Independent current checks: the private pinned exact checker sources and their dependencies were copied into an isolated temporary directory; both `bash replay-retained.sh 12 10` and `bash replay-retained.sh 13 10` generated the catalogue and compiled and entered the search with assertions enabled. A 120-second cap was set for each. The 13-point run reached one first type (partial prefixes 2 / 80 / 12895 / 386674 / 939, no graphs or survivors) before its 120-second timeout (exit 124); the 12-point run also timed out (exit 124), after one first type (partial prefixes 2 / 178 / 193839 / 5211269, 213 graphs, no survivors). No failure had been seen in the completed preparation/partial search. The new four-mark structural arguments are written proofs, not a fresh full Lean replay. All nine previous public refutations have already independently replayed in the ninth edition; they are not rerun for this change.

## Eleventh-edition update (24 December)

Math pin `a130aab0a672b1954b2d9f307eef8f96b3f7632e`; 29 updated/new source blobs identified and copied byte-exact, with Git SHA-1 and SHA-256 recorded. Prior editions and their replay receipts remain intact. The source [distance theorem](stahl-next/distance.md) now gives $R_4(8)=35$, $R_4(9)=30$, $R_4(n)=27$ for $n\ge10$ at the $4q-3$ fold with arbitrary marks, and sharp common tolerance 26 over all four-set folds. This is a written computer-assisted proof. The final unmarked 13/00 retained-search row reports 445,815,240 final prefixes, 1,194 graphs, 149,894 two-color nodes, and zero survivors. See [retained-search](stahl-next/retained-search.md#replay). **The final 13/00 search and full no-argument retained replay were not independently completed in this edition.** The exact reproduction command is `bash replay-retained.sh 13 00` (or `leancap-run bash replay-retained.sh 13 00` in the source environment), with assertions enabled. The prior nine RUP refutations do not verify this search.

Fresh independent upper-witness checks (not the lower-bound search): enumerated equality constructions for $n=8,\ldots,16$, checked all disjoint-set conflicts, and reproduced losses 35, 30, and 27 thereafter; repeated for two sample folds $q=1,3$ with point weights $(3i\bmod5)$. Fresh independent exact Python checks, loaded from the pinned source into memory with assertions enabled: `fourteen_centers.verify(five.caps)` passed (11 two-surplus-center cases); `triple_fourteen.verify(five.caps)` passed (24 triple-mark cases in groups 6/15/3); `retained_fourteen.verify(five.caps,five.forest)` passed (1,204 exception prefixes, retained budgets 388/451/505/559 and six reported cycle counts 1/85/46/1/15/1). The full revised `five.py` table and the new `six_losses.cpp` and `six_centers.cpp` complete runs are source-reported, not freshly replayed here. Source theorem gives size-five exact base-one price for at most four weighted points and 25 whole-ground losses at order twelve as a lower bound, not an exact distance. Last residue remains open; the sufficient test at order 14 is fold 11, predicted price 34, and at order 36 fold 16, predicted price 136. No new Lean verification or full independent mathematical audit is claimed.

## Twelfth-edition update (24 December)

Math pin `c00aced5631649ae2e0bed869166a24fe34f9534`; 25 exact changed and new continuation source blobs. The previous eleventh edition remains at `03538df9cecac171cd9855a0c0e1636b30d50a80`. The order-14 sufficient fold decreases from 11 to 6 (price 20), after the [unit-mark reduction](stahl-next/unit-fourteen.md#result): a minimum-mass first failure there has five to eight unit marks. The possible first-failure orders remain 14–36. The fold-six test itself is **unresolved**, not a theorem. New structural notes describe common triples, mixed matching prescriptions, and lifts of triple/marked-palette constraints.

Fresh independent replay of `python3 -B five.py` on the pinned exact source and its imports exited zero; output matched `five.txt` byte for byte (782 certified profiles, empty residue-three table, residue-four sufficient Q now 2 at order 14). See [REPLAY-TWELFTH.txt](REPLAY-TWELFTH.txt). The individual medium-class, common-triple and matching checkers also passed. These finite checks do not certify the entire written proof or the unresolved fold-six test. Prior sharp size-four robustness, nine RUP replays, and incomplete exhaustive retained-search/Lean verification boundaries remain unchanged.

## Thirteenth-edition update (24 December)

Math pin `e71343f7155b08721b1b4731c85f6573363f97ca`; fifteen exact changed or new continuation source blobs. The previous twelfth edition remains at `f4254e4fe2af45928fd843e7970e430975ae496c`. The [fourteen-point theorem](stahl-next/fourteen.md#theorem) now proves the arbitrary nonnegative integral point-weight price $6+W$ at base one, hence all folds at fourteen. This closes the earlier fold-six test. A [fifteen-point exclusion](stahl-next/fifteen-weights.md#result) removes weights four and five in a minimum-mass first failure. The new sufficient fold at fifteen is 16, with price 52; that test and the rest of the last-residue joint frontier at orders 15–36 remain open. The supplementary projection, selection, four-set graph and parity notes have their stated mathematical hypotheses.

Fresh independent replay of `five.verify()` using exact pinned Python sources and all imported data in an in-memory loader (read-only execution environment, assertions enabled) finished with exit status zero. Its full output is **byte-identical** to the archived `five.txt` (SHA-256 `a07e4588fdfeb7058bdf7d1ae076ef600b36047ed53bcdd5416da4644edc86bc`); see [REPLAY-THIRTEENTH.txt](REPLAY-THIRTEENTH.txt). This includes the new fourteen-point triple checks (103 and 201 prefixes), the seven third-point prefix counts (407, 907, 939, 1027, 1272, 1274, 1329), last fourteen-point rows 14/10/3 with 36,688/5,842/241 cycle tests, projection prefixes 444/245/250/16, the final 21 fifteen-point maximum-weight-four profiles and all 368 list tests. The combined table retains 782 certified profiles, an empty remaining residue-three list, and sufficient Q=4 at fifteen. The mathematical proof is computer-assisted; the replay is not a full independent proof audit or a Lean formalization. Earlier large retained-search and separate RUP/Lean boundaries are unchanged.

## Fourteenth-edition update (24 December)

Math pin `6f0b8b6f1121ac5392c63a15efa9dbcc2feb2d52`; eight changed/new exact continuation source blobs. The previous edition remains at `863e6dcaa6bd0bce7d7190996d55744c93980dd1`. The [ordinary square-cover theorem](stahl-next/square-cover.md#theorem) gives $h+2q\ge10$ on the sites retained by a matching on twelve points and $h+4q\ge42$ on all five-sets of twelve points, for three intersecting families and uncovered sites covered by specified individual sites or extensions of specified four-sets. The [mixed matching bounds](stahl-next/six-centers.md#arbitrary-sites-beside-four-or-five-quadruples) extend the allowed number of arbitrary sites to eleven with four prescribed quadruples and eight with five prescribed quadruples, retaining at most five sites. Neither result claims the remaining fifteen-point fold.

The full revised C++ search counts are source-reported, not independently replayed here. The exact commands are `bash replay-square-cover.sh` and `bash replay-six-centers.sh` (with the source environment's optional leancap-run wrapper). The square-cover source reports 326,448 complete odd-label prefixes and search calls 691,934 / 11,038,210 / 4,597,295 / 61,470 / 0 at zero through four squares. A fresh independent enumeration of all 10,395 twelve-point perfect matchings checked the exceptional four-quadruple pool and exact survival probabilities, with [the local replay record](REPLAY-FOURTEENTH.txt). The exceptional mask pool contains 318 matchings, peak frequency 186 at two sites; removing matchings retaining either leaves 72 with peak 32. This is a supporting small check, not the exhaustive new six-centers or square-cover search, complete proof audit, or Lean verification. The previously replayed five.py and unresolved fifteen-point frontier remain unchanged.

## Fifteenth-edition update (24 December)

Math pin `778669e703169d830e68ec95a181c732233c1469`; 26 exact changed and new continuation source blobs copied, including the new marked-loss C++ search and proof notes, the fifteen-point projection and triple-mark exclusion, and the structural parity notes. The prior fourteenth edition remains at public commit `52c049bc3bfb3e6cd4a39ff93818e62cc16d9560`. Exact object hashes and byte lengths are in SOURCE-BLOBS.tsv.

The [ten-loss theorem](stahl-next/ten-losses.md#theorem) gives exact minimum deficit 10 on the 192 retained five-sets of an arbitrary perfect matching on twelve points, for $W+3$ intersecting families against demand $1+e(S)$ with arbitrary nonnegative integral weights of sum $W$. Averaging gives global lower bounds 42, or 27/34 away from extensions of a prescribed pair/triple respectively. The latter three bounds are not asserted sharp for arbitrary weights. The exact C++ source is [ten_losses.cpp](stahl-next/ten_losses.cpp), with [loss_orbits.hpp](stahl-next/loss_orbits.hpp); replay via `bash replay-ten-losses.sh` in the continuation directory (the source environment optionally uses `leancap-run`). The source reports 1,273/242/4 targets at zero/one/two increments, 19,838,141 individual columns before and 12,611,330 after the norm test, 606,828,866 search nodes, 195,879 exact vector sums, 126,042,743 collections after restoration, and zero collections allowing at most nine losses. **The full C++ lower-bound replay freshly completed successfully, exit 0**, in a writable independent execution environment using `bash replay-ten-losses.sh` with `g++ -O3 -march=native` and assertions enabled. The final totals matched the source: all 1,273 orbits; 606,828,866 nodes, 195,879 exact sums, 126,042,743 allocations; zero/one/two increments 1,273/242/4; 19,838,141 columns, 12,611,330 norm-tested. Initial 3,249 signs, 37,729,391 pairs, 5,183,445 passed, 4,425,198 signs. The independent hexagon program reproduced prefix counts 16 / 96 / 576 / 3,246 / 13,704 / 39,165 / 69,632 / 42,047 / 3,527 / 357 / 0, local loss 10 and global 42. See the independent replay summary below. This verifies the finite calculation, not a complete independent written-proof review or Lean verification. A fresh independent enumeration checked the hexagon upper witness on all 192 retained sites, exactly ten uncovered, no disjoint-pair color conflicts, and the 42/27/34 averaging conversion. The upper witness and conversion check do not certify the lower-bound search.

Fresh full `five.verify()` on the pinned original scripts and data returned normally with all assertions enabled. Its output normalized from terminal CRLF to LF matches the exact 7,155-byte archive `five.txt`. The replay harness initially raised KeyError only in its final comparison after all checks returned, because the reference archive was not included in the in-memory payload; a separate exact comparison against the pinned archive passed. See [REPLAY-FIFTEENTH.txt](REPLAY-FIFTEENTH.txt). This includes the revised fourteen-point prefix tests, 1,355 deletion inputs, surplus distributions with 41 four-small-class rows excluded, 270/1,602/31,031 wide-fifteen prefixes, and 27 final triple-mark rows; the nonzero schedule counts 91/6/20,945/2,160 reproduced. The full table again gives 782 certified profiles, no remaining residue-three tests, and sufficient Q=3 at fifteen, i.e. the still-open fold-eleven test with predicted price 37. Minimum-mass first failures there have only unit and double marks. Possible first-failure orders 15–36 remain unchanged. The new parity/crossing structural results have their own explicit hypotheses and do not prove the open test. No complete Lean or independent full written-proof review is claimed.

## Sixteenth-edition independent check

The 36 changed continuation source blobs are pinned to Math `80ad5b462cd825498230e73cc383726c03b23fb1`; all exact source identities and SHA-256 values are recorded in the manifests. The 15th edition remains at public commit `fb9975eba58f3d3b11f090dad3302a41906ad586`.

From `stahl-next/` run:
```sh
for script in losses_eleven.py low_fifteen.py doubles_fifteen.py four_small.py two_surpluses.py; do
  python3 -B "$script"
done
```
All five checks freshly completed with assertions enabled (exit 0, Python 3.12). The eight remaining distributions come from 468 unit-weight and 232 one-double rows with two surplus points, not the whole problem. The checker retains 744 and 26 comparisons respectively. See [REPLAY-SIXTEENTH.txt](REPLAY-SIXTEENTH.txt). The new C++ searches (`cycle_cover.cpp`, `mixed_lists.cpp`, `triple_lists.cpp`, updated `six_centers.cpp`), `pair_paths.py` and the five mixed-two clause refutations were not freshly replayed. Exact compressed fixtures are included. No full mathematical proof audit or Lean verification is asserted; earlier verification records remain unchanged.

## Seventeenth-edition independent check

The 39 changed continuation source blobs are pinned to Math `cc14ab5bdbdfd958c8e161bde687431d49e091d8`; all are exact source blobs and their SHA-256 values appear in the manifests. The sixteenth edition remains available at public commit `19e17ef721919ce8c6d24ddaabefdd7b071aba0e`.

From `stahl-next/` run:
```sh
bash replay-last-triples.sh
for script in filled_double.py paid_fifteen.py strict_surplus.py unit_surpluses.py size_375.py size_369.py mixed_thirteen.py; do
  python3 -B "$script"
done
```
The last-triples C++ checker completed the 53,748 and 661,508 comparisons, with one refinement at three four-sets, none at four. All eight Python checks completed exit 0 with assertions enabled. The paired-thirteen RUP refutation is included as its exact source fixture; it was not freshly replayed. The other new C++ computations (strict-lists, cycle-cover seven-pair variant, mixed-lists) remain source-reported. See [REPLAY-SEVENTEENTH.txt](REPLAY-SEVENTEENTH.txt). The previously published replay records are unchanged. No full independent mathematical proof audit or new Lean verification is claimed.

## Eighteenth-edition independent check

The 34 changed continuation source blobs are pinned to Math `6bc08e0ca611f21a192b65c35b4c29328e2b9994`; their exact Git identity and SHA-256 appear in the manifests. Previous seventeenth edition remains at `cbd666d6183e24b71ddb8225898f6e390963eece`.

From `stahl-next/` run:
```sh
python3 -B unpaid_fifteen.py
python3 -B thirtysix.py
python3 -B short_tails.py
python3 -B check_degree_prices.py
python3 -B filled_units.py
python3 -B six_double.py
python3 -B six_units.py
python3 -B seven_units.py
python3 -B two_unpaid.py
python3 -B five_edges.py
python3 -B unit_fifteen.py
python3 -B five.py | diff -u five.txt -
```
The eleven independent targeted Python checks completed successfully with assertions enabled: the final unpaid fifteen-point budgets, 11 profiles at 36, six short-tail prefix lists, degree placement and rebate checks, and the subsidiary class-distribution bounds. See [REPLAY-EIGHTEENTH.txt](REPLAY-EIGHTEENTH.txt). The full cumulative `five.py` run completed independently at Math `29a0851cb6cd191b6b1758e1d73d958f2d21cbca` (the continuation directory is unchanged at the edition pin). All 100 Python/five.txt files and five further .txt inputs were checked for exact Git identity; the output matched archived `five.txt` byte-for-byte via `cmp`, exit 0 (3m53.782s wall). All 793 certified profiles passed. The residual sufficient Q table covers 16–35. The new size-four replay-distance.sh wrapper and new five_edges.cpp computation are not independently rerun. No full Lean or specialist proof audit is claimed; previous receipts remain intact.

## Nineteenth-edition independent check

The 32 changed continuation source blobs are pinned to Math `fb8c61daf74757a517cf3c3bab1f6fce405e9d0c`; their exact Git identities and SHA-256 values appear in the manifests. Previous eighteenth edition and cumulative replay receipt remain at `68922c2897255a5eafa9029899e6873dc14c3a9e`.

From `stahl-next/` run:
```sh
for script in paid_centers.py sorted_link.py retained_five.py thirtyfive.py thirtyfour.py thirtythree.py thirtytwo.py check_degree_prices.py check_nonforced.py check_triangle_prices.py; do
  python3 -B "$script"
done
```
All ten targeted Python checks completed with assertions enabled. The paid-center counts total 29,179. The four new order exclusions cover 80+38+77+289=484 price rows with positive margins, and the smaller numerical tests include 81,454 aligned configurations, 1,386 graph-and-mark samples, 33,867 labelled small graphs, and 114 sampled graphs. See [REPLAY-NINETEENTH.txt](REPLAY-NINETEENTH.txt). The latest cumulative `five.py | diff -u five.txt -` equivalent was independently executed with pinned numeric text and exact source imports; captured five.verify() output matched the whole archive exactly, with no normalization or truncation (13,221 ASCII bytes, 862 certified profiles; exit 0). The eighteenth-edition full replay remains separately documented. The new written column arguments, like other general proofs, are not newly independently verified. No complete Lean or written-proof audit is claimed.

## Twentieth-edition independent check

The 19 changed continuation source blobs are pinned to Math `1fee9b58346bb47f35f4e9ff61bc80d26871fd02`; their exact Git identities and SHA-256 values appear in the manifests. The previous nineteenth edition with cumulative replay remains at `f8a013b5a15a9ec95ccf352aabe9dadf47359cdf`.

From `stahl-next/` run:
```sh
for script in triple_mass.py triple_units.py paid_centers.py; do
  python3 -B "$script"
done
for src in rainbow_greedy rainbow_triples; do
  g++ -O3 -std=c++17 -Wall -Wextra "$src.cpp" -o "/tmp/$src"
  "/tmp/$src"
done
```
All three Python targeted checks completed with assertions enabled: 12,909 triple-mass comparisons, 48,355 triple-unit comparisons, final 216 prefixes, and 29,179 paid-center comparisons. Both C++ rainbow checks independently reran from exact Git blobs with exit 0 and zero terminal-depth survivors. See [REPLAY-TWENTIETH.txt](REPLAY-TWENTIETH.txt). The full cumulative current `five.py | diff -u five.txt -` equivalent completed independently using exact pinned Python inputs and data. Captured output matched the complete archive exactly, with no normalization or truncation (13,528 ASCII bytes, 862 certified profiles, Q3 at 16 and Q4 at 17–31). Exit 0. The earlier full replay used different source text; the rainbow written implications and general marked-palette proofs are not independently audited. No complete Lean or written-proof audit is claimed.

## Twenty-first-edition independent check

The 33 changed continuation source blobs (including the new exact compressed proof fixture) are pinned to Math `e82b5816799e611d24a616a2018163e4116a6809`; their exact Git identities and SHA-256 values appear in the manifests. The previous twentieth edition and cumulative replay remain at `a32dd14224405b92d426847aae05097b62700f0a`.

From `stahl-next/` run:
```sh
for script in triple_units.py thirtyone.py check_paired_marks.py rainbow_slots.py; do
  python3 -B "$script"
done
```
All four targeted checks freshly completed with assertions enabled. The order-31 checker covers 19 profiles/212 price rows with strictly positive minimum scaled margin 6,046,312. The triple-unit comparison counts total 49,555, paired-mark checks cover 129,024 labelled graphs and 864 grouped samples, and the rainbow-slots certificate verifies 9,355 inputs, 33,668 additions, empty clause, xz integrity and exit 0. See [REPLAY-TWENTY-FIRST.txt](REPLAY-TWENTY-FIRST.txt). The full current cumulative `five.py | diff -u five.txt -` equivalent independently completed using exact pinned source and numerical input text. Captured output matched the whole archive exactly without normalization or truncation (13,644 ASCII bytes, 881 certified profiles; exit 0). No implied new Lean or independent full written-proof verification.


## Twenty-second-edition independent targeted replay (25 December UTC)

Pinned Math `7fc8ea881b590fc0de7b714f958a9b94f41c5a0e` updates seven sources and adds 27 exact source files. All copied source Git identities and checksums match the pinned revision. Previous local fixtures, earlier proof/checker sources and old editions are preserved. In a clean temporary directory, with assertions enabled, the following commands passed:

```sh
cd stahl-next
for script in check_colored_edges.py check_pair_overlap.py check_paired_marks.py no_triple.py mass_ten.py surplus_degrees.py double_ten.py thirty.py; do
  python3 -B "$script"
done
```

Fresh exact order-30 table: 20 profiles, 698 integer rows, minimum scaled margin 2,364,734; the retained-five-set gaps were 20 with minimum new-pair gain 11. The no-triple test checked 480 mass-seven and 236 mass-eight rows; the repeated-center mass table, mass-ten double groups and unique eighteen-point degree condition all returned their asserted outputs. The colored-edge, pair-overlap and paired-mark finite samples were reproduced. See [REPLAY-TWENTY-SECOND.txt](REPLAY-TWENTY-SECOND.txt) for actual output. The cumulative `five.txt` is an exact source archive of 14,684 ASCII bytes, 901 certified profiles, residue-three tests empty and sufficient fold eleven at each order 16–29. The fresh complete replay independently passed: `set -o pipefail; python3 -B five.py | diff - five.txt` returned exit status zero, with output exactly matching all 14,684 bytes, in 3m22.680s wall time. All 157 downloaded proof/checker inputs (125 Python scripts, 12 ASCII tables and 20 source documents) matched their pinned Math Git blob SHA before replay. No full independent written-proof audit or Lean verification is asserted. The last residue remains open; order 30 is ruled out only as a first failure.

## Twenty-third-edition fresh replay (25 December UTC)

The 32 revised exact mathematical source files are pinned to Math `9a390f7a622d312aa7be4021218dff409e7386aa`. The 374 retrieved .md/.py/.txt source/checker paths matched their pinned Math Git blob SHA before replay. All nine new/updated targeted Python checks completed with assertions enabled, including the 15 order-29 profiles and 1,042 exact price rows (minimum positive margin 2,469,013 at scale $10^6$), cross-mixed bounds, one-double exclusion, and the marked-supply test. The complete output in [REPLAY-TWENTY-THIRD.txt](REPLAY-TWENTY-THIRD.txt) includes every result. Fresh cumulative `set -eo pipefail; time python3 -B five.py | diff - five.txt` exited 0: exact match of the 15,769-byte ASCII archive, 916 certified profiles, residue-three tests empty, sufficient fold eleven at orders 16–28. Wall time 4m19.323s. The last residue remains open; order 29 cannot be a first failure. Minimum-mass first failures have at most one double. No full written-proof reconstruction or Lean certification is asserted.

## Twenty-fourth-edition independent check

The six new source blobs are pinned to Math `b4a7210a366f95eb768a478061bccf7d6abec9ea`. Fresh checks on exact sources with Python 3.12.16 and assertions enabled:

```sh
cd stahl-next
python3 -B test28.py
python3 -B audit28.py
python3 -B check28.py 4
```

All three commands exited zero. The new checker verifies 936 integer price rows, all eight possible order-28 mass/support profiles and the cover of all required integer rectangles. Minimum positive margin is 2,816,376 (scaled by $10^6$). Test and audit checks verify 1,420,313 small-ground comparisons and all 17 active-charge rows, respectively. [REPLAY-TWENTY-FOURTH.txt](REPLAY-TWENTY-FOURTH.txt) records exact output and hashes. The earlier 916-profile cumulative replay is unchanged: its printed upper endpoint 28 is intersected with the new, separate order-28 exclusion. The remaining first-failure range is 16–27, with all twelve fold-eleven tests open. This is an induction step, not unconditional order-28 evaluation. No full handwritten-proof audit or Lean certification asserted.

## Twenty-fifth-edition independent check

Pin: Math `546b838416c3d7002f5d1f58d98ed3e997462651`. All 171 exact `.py` and `.txt` files in the top-level proof directory were independently retrieved and their Git identity checked before replay (this is the input directory, not a claim that each file was executed). The six new price checkers and four-profile program, run with Python assertions enabled, all exited zero:

```sh
cd stahl-next
for test in check_ten27.py check_nine27.py check_eight_double27.py check_seven_double27.py check_six_no_hm27.py check_six_core27.py four_profiles27.py sphere_nine.py sphere_chains.py; do
  python3 -B "$test"
done
set -o pipefail
python3 -B five.py | diff - five.txt
```

The six price tables comprise 6, 139, 29, 230, 82 and 12 rows, respectively; all coverage obligations in the scripts are discharged, with positive minimum integer margins of 121919843, 323977, 5143030, 6438544, 1020973 and 125992555 at scale one million. Four-profile ceilings and forced repetition bounds agree with the source. The two sphere scripts are finite diagnostics in their stated small configurations, not formal checks of general parity claims. The 931-profile cumulative output (16,092 bytes) includes order 28 and is separate from the specialized order-27 price checks. Only unit supports 6, 7 and 8 remain at 27; 27 is not closed, and neither are the other first-failure orders 16–26. See [REPLAY-TWENTY-FIFTH.txt](REPLAY-TWENTY-FIFTH.txt). No fresh full Lean verification or complete written-proof audit is claimed.

## Twenty-sixth-edition fresh checks

See [REPLAY-TWENTY-SIXTH.txt](REPLAY-TWENTY-SIXTH.txt). The unchanged cumulative arithmetic scripts and archived output retain the prior independent 931-profile replay; new arithmetic and SAT/propagation tests are recorded separately. The source is an additional research draft, not a new all-orders or Lean certification.

## Twenty-seventh-edition fresh checks

See [REPLAY-TWENTY-SEVENTH.txt](REPLAY-TWENTY-SEVENTH.txt) for exact replay scope and results. The source is pinned to Math `cda40e4d7bbdc171f841f120da4257efc038ba59`; the written reductions and partial-domain diagnostics do not certify the full conjecture or close any of the twelve remaining tests.

## Twenty-eighth-edition fresh checks

Nine targeted exact-check entry points completed successfully with assertions enabled (see [REPLAY-TWENTY-EIGHTH.txt](REPLAY-TWENTY-EIGHTH.txt)). The 97 source inputs were checked against pinned Math Git blob identities; 13 exact originals, including 12 new files and the updated handoff, are preserved. The unchanged 931-profile integrated checker retains the prior fresh replay. Both mass-nine patterns are excluded under the minimum-mass first-failure hypotheses at sixteen, not the entire order. The sharp 81-loss theorem concerns the stated star/triangle families; the unrestricted problem is still open. No complete independently audited combinatorial argument or full Lean certification is asserted.
