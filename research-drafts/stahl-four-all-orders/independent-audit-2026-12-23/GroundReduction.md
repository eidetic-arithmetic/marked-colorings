# Ground-size reduction and ordinary base case (independent Lean checkpoint)

This is the concrete discharge of item 1 in OBLIGATIONS.md. It is not the complete size-four theorem.

`GroundReduction.lean` imports the previously audited actual Boolean four-set and palette cover formalization `StahlFour.lean` and `StarSeparation.lean`. The ground map is the increasing injection skipping an arbitrary x ∈ Fin(n+1), with a proved inverse on all unequal points. A proved actual finRange permutation and countP identity retain four-element cardinality. Covers restrict along the lifted mask, and intersection witnesses cannot lie at the deleted point.

All full stars centered at x have zero incidence after deleting x. The proof explicitly zeros their weight before restricting and proves the exact palette length drop by a(x). Thus previously known least smaller-order lower bound forces a(x) ≤ q−1. Appending a list of empty intersecting families pads any short cover to palette length q(n+1)−7. Separation collects all possible stars without decreasing incidence; the actual smaller-fold counterexample is ruled out by the explicit lower bound at q−1. The conclusion of `ground_normalize_failure` is a real marked nonstar residual of exact length n+1+weight(e)−7, with cover base 1, every point mark ≤ q−1 and some equal to q−1.

The rank-eight case `ground_eight_lower` is unconditional: two explicit disjoint four-subsets require pairwise disjoint palette names.

`ground_all_last_residue_of_exclusion` uses strong induction on the actual ground size and induction on q. Its assumptions are:
- the ordinary coloring lower bound for all n≥9; still needs a genuine independent formal Lovasz/Schrijver or equivalent certificate (no hidden q=1 assumption);
- exclusion of all actual marked nonstar residuals of the above normal form at n≥9, q≥2. This is where the structural and finite-computational obligations in the manuscript remain.

The downstream all-residue lower/upper equality still needs the two-name descent/canonical maps; this file does not claim it.

## Verify
Compile with the pinned official Lean 4.36.0 release, Std only, no mathlib, from this directory:

```sh
export LEAN_PATH=.
lean -o StahlFour.olean StahlFour.lean
lean -o StarSeparation.olean StarSeparation.lean
lean -o GroundReduction.olean GroundReduction.lean
```

All three fresh compilations exited zero. See `GroundReduction.log` for source SHA-256 and the thirteen new declaration axiom audit, all only standard Lean axioms. There are no new axioms, sorry/admit placeholders, native_decide, or compiler reflection claims. Proof compilation is not an independent external peer review of the full paper. Source checkpoint fa0164a462305ee0314eaeae5c2adf9bf18d3775.
