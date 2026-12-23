# Independent verification checkpoint — 23 December 2026

This is a separate ongoing verification of the size-four Stahl manuscript, not a certificate for the advertised all-orders theorem.

`StahlFour.lean` defines the actual vertices by Boolean membership masks on `Fin n` with exactly four true entries, colors by intersecting families, and palettes by lists of indexed family occurrences (repeated families are permitted as distinct colors). Coverage demands are the base fold plus the sum of the point marks. It proves the full-star padding construction, its incidence count, the marked lower bound conditional on the corresponding uniform lower bound, and the equivalence of the final-residue and arbitrary-mark **lower-bound statements** for n ≥ 8. These proofs use no mathematical axioms beyond Lean's standard `propext`, `Classical.choice` and `Quot.sound` (star intersection needs none). The reduction is not a proof of either equivalent statement unconditionally.

Replay: Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9; `lean StahlFour.lean`. This file uses only pinned Lean Std, so Mathlib installation is not required for this checkpoint. All printed audit declarations compile without `sorryAx`. The complete all-orders headline needs the first-failure normalization, combinatorial structural exclusions, finite Boolean certificate soundness and coverage, and the cited extremal and chromatic results to be linked to these precise definitions.

The independent check of `check_roles.py` completed successfully. The 15-component certificate replay and full structural audit are in progress.
