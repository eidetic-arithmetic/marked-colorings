# Step 7 — Canonical upper palettes and the actual two-name descent

The new file imports the previously audited `StahlFour.lean` and uses the actual `FourSet`, `Family`, `Intersecting`, `incidence`, and `Covers` definitions. It has no proof holes and compiles with Lean 4.36.0 (release 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9), Std only. See [UpperDescent.log](UpperDescent.log) for 16 audited axiom declarations.

* `shifted` and `descentScan` implement a two-name recoloring on the ordered residual palette: if both removed names occur at a vertex, add its first absent residual name; if neither occurs, drop its first present name; if exactly one occurs, retain the residual names. The output length is precisely two fewer. The proof compares the first new name to the previous names at every other vertex. `shifted_intersecting`, `descentScan_intersecting`, and the three exact count identities formalize the induced cover, rather than relying on an abstract graph-homomorphism assertion.
* `two_fold_cardinality` derives a palette lower bound of (2b) from explicit disjoint four-sets and the actual intersection condition, for any (n\ge8) and uniform demand (b). This removes the length assumption from `two_name_descent`, which takes demand (b\ge2) to (b-1) and removes exactly two palette names. `iterated_two_name_descent` establishes the corresponding (r)-step result.
* `affine_palette_upper` constructs an actual cover of demand (4q-r+e(S)) with exactly (qn-2r+\operatorname{weight}(e)) names, for every (n\ge8,q\ge1,0\le r<4) and every nonnegative integral point-weight function. This is unconditional. It uses (q) copies of all natural stars, the recoloring just proved, and marked stars.
* `stahl_lower_from_last` proves all uniform lower residues from the genuine graph-cover statement `LastResidueLower n`; `affine_palette_lower_from_last` derives all marked lower residues; `stahl_marked_exact_from_last` assembles the exact formula conditional on that one remaining real graph statement. `stahl_eight_exact` proves the entire marked formula for (n=8) unconditionally.

The remaining main obligation is the last-residue lower bound for every (n>8), including formalizing other classical small-order input, the numerical certificate bridges, and the structural exclusion proof. This file does not assert any of those as proved. The published full theorem should be assembled only when they have proof terms.

Reproduction (run in this audit folder with the pinned Lean executable):
```sh
LEAN_PATH=. lean -o StahlFour.olean StahlFour.lean
LEAN_PATH=. lean -o UpperDescent.olean UpperDescent.lean
```
