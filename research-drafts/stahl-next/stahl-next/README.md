# Marked losses and higher uniformity

This continuation keeps the new proofs separate from the audit of the earlier [size-four manuscript](../stahl-four/README.md).

* [Three arbitrary missing incidences](four.md#theorem) gives the full affine price for all four-subset orders and folds without SAT. It also allows additional losses at small palette sizes. The main step is [induction with a variable tolerance](four.md#reduction). Run `python3 four.py` and compare [four.txt](four.txt). This uses Python's standard library and the sibling directory. The proof is computer-assisted and has not been formalized in Lean.
* Open questions include the sharp distance to a cheaper cover and the two remaining residues at uniformity five. A sharp distance would give the actual cost of changing the local requirements rather than only the price at one demand vector.

## Five-subsets

[The double-demand theorem](five.md#theorems) proves the residue-three formula through nineteen points. The [general cycle lemma](five.md#a-general-cycle-lemma) reserves earlier steps of a linear forest to protect later cuts. The [single-demand certificates](five.md#single-demand-certificates) reduce the upper end of the other frontier to 42. Run `python3 five.py` and compare [five.txt](five.txt). The [713 price rows](prices.txt) are inputs checked by exact arithmetic. The principal open question is to eliminate the remaining marked residuals, starting with order 20 for double demand and order 12 for single demand.

## Distance to saving a name

The [finite template theorem](robustness.md#a-finite-theorem-for-all-ranks) handles all fixed ranks and residues, unbounded point weights and arbitrary prescribed local losses up to a polynomial budget. It expresses the exact minimum total loss by a finite list of polynomials with bounded weight tests. The [small-residue evaluations](robustness.md#the-first-three-residues) include an eventual closed formula at residue one and a sharp leading coefficient at residue two. Run `python3 check_radius.py` for direct checks of the constructions. Computing the rank-four base-one constant and shrinking the theoretical list to practical size are open.

[Local palettes](neighborhoods.md#theorem) settle the twelve-point single-demand price for arbitrarily large weights on at most two points. The constraints force a common palette on two overlapping six-sets even if the total number of colors is unbounded. Run `python3 neighborhoods.py` for both statements and ranks two through five.
