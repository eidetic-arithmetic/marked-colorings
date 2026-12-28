# Checked marked-coloring continuation — 28 December 2026

**Jason Gray and Nick Etz. Research drafts.** The original mathematical documents credit their AI collaborators and checking contributions.

**The unrestricted Stahl conjecture remains open, beginning at rank six across all widths.** The source's checked stopping checkpoint is `1f49d537772e`. The private working notes after that checkpoint were expressly separated pending review and are not included here.

## New mathematics

* [All-width full-trace contraction](stahl-next/Critical-Gaps.md): on a full trace cube with the hypothetical saving price W+2u+h−1, bad names determined by at most D coordinates can be merged down to O(h^(3/2)·2^((D−h)/2)) points with all surviving lists preserved, independently of the marks. Both the bounded-dependence and full-trace conditions matter.
* [Sharp two-lift obstruction](stahl-next/Two-Lift-Obstruction.md): at the benchmark price, for any pair deletion and any choice of mixing the two lists, all but one of the point names may be forced to lose an occurrence; exponentially many rows need names outside both old lifts. The repair preserves any one chosen retained point name. This example has **one more name than a saving** and is not a counterexample to Stahl. [Two-name rewrites](stahl-next/Two-Name-Rewrite.md) and [surviving-name contractions](stahl-next/Surviving-Names.md) identify distinct whole-name repair mechanisms and their compatibility limits.
* [Crossing faces](stahl-next/Crossing-Faces.md) rules out width-two savings under the stated at-most-ten-coordinate/core hypotheses, with no bound on mark sizes. [Critical triples](stahl-next/Critical-Triples.md) excludes order-seven bad names on the full trace cube and gives a bounded-order contraction bound. [Two-name sign theorem](stahl-next/Two-Name-Sign.md) derives a monotone sign cut and excludes certain width-two savings with just two unrestricted names.
* [Omission trees](stahl-next/Omission-Trees.md) computes signed common-tree charges for actual names. [Saving laws](stahl-next/Saving-Laws.md) gives consistent laws on at most four sites at budget W+h+1, for every k≥4, and a positive-semidefinite pair matrix for k≥7. Neither is a global coloring at that budget. The finite construction uses stars and one residual label, so a joint coloring would contradict ordinary Kneser.
* [Repaired rank-five replay](stahl-next/Recovery-913f.md): the source reports all fourteen groups and 27 archived refutations passing, and the bytewise match of 1,041 generated proof-stream fingerprints. The existing theorem is the exact marked size-five price at all widths/folds. [The width-two rank-thirteen theorem](stahl-next/Fourteen-Signs.md) and the at-most-27-marked-point result are earlier, distinct published claims.

## Verification scope

The continuation preserves the actual written proofs rather than the unreviewed working notes. The latest private checked guide reports that Sol checked the full-trace bound, two-lift example and repair, crossing faces and sign theorem. The width-two rank-thirteen source reports a fresh upper calculation of 2,556,550 lists and a lower calculation on 52 positive-definite matrices. These are source-reported, not fresh runs for this export.

An independent JavaScript integer-arithmetic translation of [saving_laws.py](stahl-next/saving_laws.py) enumerated all 210 rank-four and 5,257 rank-seven four-site membership types, reconstructing the full masses and all six pair coincidences. At rank four it found two distinct all-equal masses and eigenvalue numerators `[559,84,4,7,-1]`; at rank seven it found 222 distinct all-equal masses and eigenvalue numerators `[1003990988,101547212,3311088,0,0,46560,0,3920]`. The rank-seven positive-semidefinite and constant-direction tests passed. This checks the finite data used by the four-site law, not the entire written derivation or a global marked-coloring theorem.

No new full Lean certification, SAT replay, external specialist review or unrestricted proof is asserted. The unbounded-dependence/full-trace reduction and simultaneous repair remain open. Historical links in exact source documents may refer to older handoffs kept private; the earlier published [local-color descent](continuation-0849/README.md) and [pivot transfer](continuation-1049/README.md) are also copied at canonical relative paths where needed.

## Provenance

All 18 mathematical source/checker files in [the blob manifest](CHECKED-CONTINUATION-2026-12-28.tsv) match the pinned Math source `974275704e348b5d901d7d20628452d1b70ad757` by Git blob ID. Eleven are selected new-to-this-collection files: ten mathematical notes (including replay note) and the four-site checker. Seven already-public mathematical sources/checkers are reproduced without changes at canonical paths to preserve relative links. The older public versions remain in history; no source content was modified.
