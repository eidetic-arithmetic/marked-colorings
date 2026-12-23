# Continued independent formalization — 23 December 2026

New executable Lean 4.36.0 modules extend the [initial audit](README.md) and its existing [obligations](OBLIGATIONS.md). This is a fourth checkpoint, not a completed all-order proof. Exact Math-source blob identities are indexed below.

## Checked proofs now included

- [GroundReduction.lean](GroundReduction.lean), [proof guide](GroundReduction.md), [fresh compilation and axiom audit](GroundReduction.log): actual four-set-mask deletion, preserved membership cardinality and intersection, restriction of palette covers, removal of all stars centered at the deleted point; smaller-order and smaller-fold bounds force normalized least-failure residuals. The induction assembly explicitly retains ordinary Kneser lower bounds and residual exclusion as its remaining inputs.
- [GroundNine.lean](GroundNine.lean), [log](GroundNine.log): unconditional nine-point last-residue lower bound from an actual cyclic family. The eight-point lower base is also unconditional in GroundReduction.
- [CNFMoreVerification.md](CNFMoreVerification.md), [actual instantiated theorems](CNFMoreInstances.lean), [checker replay](CNFMoreReplay.log): all 26 canonical graph-to-CNF bridges compile and their generated formulas exactly match all archived variables and clause sequences in order (native evaluation). The generic palette automorphism covers both groups of anchor demands, including 3+1 and 2+2; actual clipped/repeated loss demands used. The named graph obstructions still require explicit concrete checker acceptance, which the previous proved-sound checker accepted natively. Full kernel normalization of acceptance and general orbit/exhaustiveness transport are distinct.
- [UpperDescent.lean](UpperDescent.lean), [proof guide](UpperDescent.md), [axiom log](UpperDescent.log): actual two-name recoloring preserves disjointness and exact name counts, yielding canonical marked upper bounds for every size-four order/fold/residue. All-residue and marked lower/equality reduce to the actual last-residue lower bound. An unconditional full marked equality at eight points follows.

All reported theorem dependencies are only standard Lean axioms. No full-size theorem, classical theorem premise, or concrete certificate acceptance is silently treated as an axiom. Other proof tracks are still in progress.

[Source provenance](CONTINUATION-SOURCES.tsv) records the pinned private revision and Git blob hashes. The original paper and archive remain unchanged.
