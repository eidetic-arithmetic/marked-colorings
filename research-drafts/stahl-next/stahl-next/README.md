# Marked losses and higher uniformity

[Research handoff](HANDOFF.md) covers the common formulation, proof strategy, limitations and next experiments.

This continuation keeps the new proofs separate from the audit of the earlier [size-four manuscript](../stahl-four/README.md).

* [Five arbitrary missing incidences](four.md#theorem) gives the full affine price for all four-subset orders and folds without SAT. It also allows additional losses at small palette sizes. The main step is [induction with a variable tolerance](four.md#reduction). Run `python3 four.py` and compare [four.txt](four.txt). This uses Python's standard library and the sibling directory. The proof is computer-assisted and has not been formalized in Lean.
* Open questions include the sharp distance to a cheaper cover and the last remaining residue at uniformity five. A sharp distance would give the actual cost of changing the local requirements rather than only the price at one demand vector.

## Five-subsets

[The double-demand theorem](five.md#theorems) proves the residue-three formula at every order by [batch deletion](five.md#batch-deletion). The [general cycle lemma](five.md#a-general-cycle-lemma) reserves earlier steps of a linear forest to protect later cuts. The [single-demand certificates](five.md#single-demand-certificates) reduce the upper end of the other frontier to 40. Run `python3 five.py` and compare [five.txt](five.txt). The [713 price rows](prices.txt) are inputs checked by exact arithmetic. The principal open question is to eliminate the remaining marked residuals, starting with order 12 for single demand.

## Distance to saving a name

The [finite template theorem](robustness.md#a-finite-theorem-for-all-ranks) handles all fixed ranks and residues, unbounded point weights and arbitrary prescribed local losses up to a polynomial budget. It expresses the exact minimum total loss by a finite list of polynomials with bounded weight tests. The [small-residue evaluations](robustness.md#the-first-three-residues) include an eventual closed formula at residue one and a sharp leading coefficient at residue two. Run `python3 check_radius.py` for direct checks of the constructions. Computing the rank-four base-one constant and shrinking the theoretical list to practical size are open.

[Local palettes](neighborhoods.md#theorem) settle the twelve-point single-demand price for arbitrarily large weights on at most two points. The constraints force a common palette on two overlapping six-sets even if the total number of colors is unbounded. Run `python3 neighborhoods.py` for both statements and ranks two through five.

[Winding proof in all ranks](winding.md) replaces the finite local palette search. It forces a rainbow Johnson triangle on odd order and a shared two-color palette on even order. Thus arbitrary one- and two-point marks at order 2k+2 have exact price 4 plus their total for every rank k at least two. The finite searches remain regression checks.

[Sharp distance for classes of diversity at most three and triangle classes](triangle-radius.md) gives 27 for the unmarked restricted problem from ten points onwards. This also improves the unrestricted upper bound to 27 at residue three in every rank, in leading coefficient units. Run `python3 triangle_radius.py`.

[Rank-independent leading coefficient](radius-core.md) reduces residue r in every ambient rank to a finite optimization on (r+1)-sets with constraints on smaller traces. At rank four the full distance stabilizes by order 18 under zero extension. Run `python3 radius_core.py` for the weight and order bounds.

[Batch.lean](Batch.lean) proves the integer reduction behind simultaneous center deletion for all ranks. Run `lean Batch.lean`. The input hypotheses are the total surplus identity and the complementary-pair inequality. The output is a feasible smaller order and a pointwise admissible list of trimmed marks of exactly the required sum. The incidence counting, external extremal bounds and finite recursion in [five.md](five.md) remain outside this Lean theorem.

[Crossing-pair waste](five.md#crossing-pairs-at-one-mark) excludes isolated unit marks at 41 and 42. [Simultaneous crossing prices](five.md#several-simultaneous-unit-marks) eliminate all other residuals at both orders.

[Independent sets retained during cloning](radius-core.md#retaining-an-independent-set-in-the-price-calculation) leaves nine possible class profiles at order 19. Run `python3 pinned.py`.

[Endpoint deletion](endpoints.md) excludes all nine profiles. Run `python3 endpoints.py`. The unrestricted minimum is attained by order 18 at the latest.

[The cost of sharing a triple](six.md) proves exact unmarked distances **30 at nine points and 27 at ten**, with no class restriction. At nine points arbitrary marks still cost at least 27. Run `bash replay27.sh` for the finite checks. The same note includes all-order restricted results for diversity eight and for common triples. A strict improvement now requires positive mark mass at order ten or a remaining case at orders 11–18. The search in `seek27.cpp` is heuristic.

[Three marked points](trace-bound.md) gives a necessary orientation condition for arbitrary masses. Run `python3 trace_bound.py` for the eight-point bound. The [minimal six-trace fixture](trace-bound.md#minimal-six-trace-obstruction-to-local-orientation-sufficiency) passes every local orientation but fails global palette-equality closure; the same script checks it. This does not settle the price.

[Shared transversals](layers.md#an-exact-sum-of-matchings) price interchangeable colors on any bipartite conflict graph with unequal integer demands. [Deleting a mark](layers.md#erasing-a-mark-without-increasing-any-loss) preserves every individual loss when the opposite side fits the remaining colors. [A ten-point calculation](layers.md#a-marked-calculation-at-order-ten) raises a one-color bound of 15 to an exact 37 for fixed outer data. Run `python3 -B layers.py`. Distinct eligibility sets still require a joint allocation.
