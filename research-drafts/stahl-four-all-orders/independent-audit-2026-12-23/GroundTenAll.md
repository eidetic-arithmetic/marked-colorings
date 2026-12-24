# Ten-point last-residue lower bound: independent finite parity proof

This checkpoint separates the genuinely checked ten-point combinatorics from
the classical extremal input. It does **not** claim an unconditional formal
proof of the all-ground-size Stahl theorem.

## Checked declarations (Lean 4.36.0, commit 611c117)

- `GroundTenAllParity.lean`: `StahlFour.GroundTenAll.no_color`. There is no
  proper assignment of four colors to the 4-subsets of a nine-point set for
  which every triple of 4-subsets with union of size at most six uses at
  most two colors. Kernel checks depend only on propext and Quot.sound.
- `GroundTenAllBridge.lean`: `cover_four_exclusion` rules out a genuine
  cover of length four on ten points with demand 1 plus a unit mark at an
  arbitrary point. It uses the actual `Covers`, `FourSet`, and
  `unitWeight` definitions, not a wrapper theorem. Counts and finite
  palette choices are verified.
- `GroundTenAllAssembly.lean`: `ordinary_from_one_mark` is unconditional.
  `ground_ten_all_folds_HM` proves `LastResidueLower 10` from the explicit
  classical `HiltonMilnerTen` (all intersecting nonstar families of
  4-subsets of 10 have size at most 75). Alternatively
  `ground_ten_all_folds_HK` uses the explicit
  `StahlStructure.HanKohayakawaBound 10` interface already present in
  HMCoreSlack. The equivalent marked lower bound is
  `ground_ten_marked_of_capacity`, with its capacity hypothesis exposed.
  Every headline dependency audit reported only propext, Classical.choice,
  and Quot.sound; no sorryAx or native_decide.

## Mathematical method

The manuscript's winding argument in stahl-next/winding.md can be made finite
when only four colors are available. Assign the colors planar coordinates
(0,0), (8,3), (-1,9), (2,4). The latter is an interior point of the triangle;
the straight-line K4 is planar. On an ordered disjoint pair (A,B), take the
difference vector from color(B) to color(A). For a move changing just one
set, ray(a,b,c,d) records whether this vector crosses the positive horizontal
ray, modulo 2. The precise Boolean test uses integer determinant and signs.
No analytical or topological theorem is imported.

The local parity identities are finite theorems checked by ordinary
`decide`: reversibility; pair-swap parity using the signs of the y differences;
fixed-partner triangle parity in each coordinate; and alternating hexagon
parity where each coordinate uses at most two colors. The hexagon check
quantifies over six elements of Fin 4.

The global contradiction is an explicit 2-chain of 58 faces: 42
fixed-partner triangles and 16 alternating hexagons. Its 102 interior edges
occur twice and the 18 boundary edges form a swap path and its swapped copy.
The boundary path in decimal bit masks is
```
(15,240) -> (15,368) -> (135,368) -> (135,312) -> (195,312)
 -> (195,284) -> (225,284) -> (225,270) -> (240,270) -> (240,15).
```
Each face theorem is applied to literal vertices, and all disjointness,
weight-four, and size-six-union side conditions are independently decided.
Adding face parities yields even boundary parity. Adding the pair-swap
identities along the boundary path and its swapped copy yields odd parity
because the terminal ordered pair is the initial one swapped. The final
`omega` contradiction uses the explicit equations, not a claim about
unverified graph homotopies or an external checker.

The face chain was obtained by finite linear elimination over GF(2): enumerate
ordered disjoint pairs of 4-subsets of nine points, edges changing just one
coordinate; add all fixed-partner triangles, then alternating hexagons over
Johnson triangles, and express the fixed swap boundary as a sum of face
boundaries. The Lean theorem lists all 58 selected faces and checks their
identities directly, independently of the generation process.

For the actual marked cover, remove the marked point x and choose a color
on each unmarked 4-subset. Disjoint sets get distinct colors by
`Intersecting`. Any three unmarked 4-subsets whose union occupies at most
six points have a common disjoint marked 4-set: choose three outside their
union and add x. This marked set needs at least two of the four color
names. It cannot be disjoint from three distinct chosen color names.
`outside_exists` supplies this complement through a finite kernel-checked
lookup, with all actual ground lifts and incidences proved. This gives the
local two-color rule and contradicts `no_color`.

## All-fold assembly

Use the existing all-fold lower bound at n=9 and induct on q. The q=1
case follows from the unconditional one-mark obstruction by adding a full
star to any supposed three-color cover. A least counterexample at n=10,
q>=2 normalizes to a true nonstar marked residual of length W+3, demand
1+e(S), W = sum(e), with some mark q-1 >= 1. The previously checked
HMCoreSlack double-counting identity gives total demand 210+84W.
The classical Hilton–Milner bound supplies capacity at most 75(W+3).
Thus 9W <= 15 and W <= 1. Positivity forces W=1 and one unit mark,
contradicting the checked four-family cover exclusion.

The only additional mathematical premise in this final n=10 all-fold
result is Hilton–Milner (or the already named HK refinement). The precise
premises are arguments, not Lean axioms. Formalization of these classical
extremal theorems and larger ground-size exclusions remain separate work.

## Replay

Compile the imports of `GroundTenAllParity.lean`, then
`GroundTenAllBridge.lean`, then `GroundTenAllAssembly.lean`, using Lean
4.36.0 with the existing audit modules on LEAN_PATH. The final source includes
`#print axioms` checks. No shared manifests or existing proof modules were
edited by this checkpoint.
