# Marked losses and higher uniformity

[Research handoff](HANDOFF.md) covers the common formulation, proof strategy, limitations and next experiments.

This continuation keeps the new proofs separate from the audit of the earlier [size-four manuscript](../stahl-four/README.md).

* [Five arbitrary missing incidences](four.md#theorem) gives the full affine price for all four-subset orders and folds without SAT. It also allows additional losses at small palette sizes. The main step is [induction with a variable tolerance](four.md#reduction). Run `python3 four.py` and compare [four.txt](four.txt). This uses Python's standard library and the sibling directory. The proof is computer-assisted and has not been formalized in Lean.
* Open questions include the sharp distance to a cheaper cover and the last remaining residue at uniformity five. A sharp distance would give the actual cost of changing the local requirements rather than only the price at one demand vector.

## Five-subsets

[The double-demand theorem](five.md#theorems) proves the residue-three formula at every order by [batch deletion](five.md#batch-deletion). The [general cycle lemma](five.md#a-general-cycle-lemma) reserves earlier steps of a linear forest to protect later cuts. The [single-demand certificates](five.md#single-demand-certificates), [two stages of cloning](forty.md#result) and [buying pairs](thirtynine.md#result) reduce the upper end of the other frontier to 38. Run `python3 five.py` and compare [five.txt](five.txt). The [713 price rows](prices.txt) are inputs checked by exact arithmetic. The principal open question is to eliminate the remaining marked residuals, starting with order 13 for single demand on at least four marked points.

[All folds at twelve points](twelve.md#theorem) gives price $4+W$ for base one and all nonnegative integer marks. [Charging diversity](twelve.md#how-many-exceptions-can-be-afforded) bounds the sum of the smallest exception counts by using a fixed total shortfall from star size. [Two stopping rules](twelve.md#two-ways-to-finish-a-deletion) let the proof leave either two or three arbitrary families.

[Two marks at thirteen](local-thirteen.md#a-local-alternative-with-arbitrarily-many-colors) proves price $5+W$ for arbitrary masses on at most two points. In any disjointness coloring of the five-sets of eleven points, eight points see four colors or two seven-sets covering the ground see three common colors. [Shadow counting](local-thirteen.md#why-a-finite-palette-suffices) removes the palette bound. Run `python3 -B local_thirteen.py` to replay the two [certificates](local-thirteen.md#certificate-specification) without a solver.

[Three marks at thirteen](three-thirteen.md#theorem) proves the same price up to support three. [A chain of swaps](three-thirteen.md#a-chain-of-swaps-in-all-ranks) links an exchange to its complement through Johnson triangles for any coloring of complementary $k$-sets by different colors with no rainbow triangle. [Three distinguished colors](three-thirteen.md#three-distinguished-colors-suffice-in-the-rainbow-case) handle the remaining branch at rank five. Run `python3 -B three_thirteen.py`.

[Perfect matching theorem](matching-cube.md#theorem) gives the full price $2d+2+W$ on $2k+2$ points for $2\le k\le5$, $1\le d\le k$, even after forbidding every set containing both endpoints of any pair in a fixed matching. [Cube orientations](matching-cube.md#from-a-coloring-to-signs) convert the lists to odd Boolean functions with a joint influence budget. [The sign inequality](matching-cube.md#proof-of-the-sign-inequality) bounds twice the mean absolute degree-five projection by total influence minus one on up to six bits. [The residual inequality](matching-cube.md#proof-of-the-residual-inequality) handles arbitrary point weights. This is a computation-free proof at twelve. The edge argument requires exactly one omitted pair. For larger even orders the retained sets become higher-dimensional cube faces.

[Four losses on every matching](cube-loss.md#theorem) gives **at least 17 arbitrary missing incidences** to save a name at twelve points for all marks. [Tilting the Fourier projection](cube-loss.md#a-tilted-sign-inequality) gives a strict numerical gap. The only exceptional test sign is [a degree-five monomial](cube-loss.md#the-monomial-case), controlled by the lattice of influences and Fourier coefficients.

[Counting a second incidence](forty.md#the-second-incidence) bounds the number of four-sets inducing exactly one edge using independent pairs through five-sets on the same ground. [Two stages of cloning](forty.md#two-stages-of-cloning) allow prices for a prescribed subset even when a global minimization must vary its size. The combination excludes all ten remaining profiles at order 40. Run `python3 -B forty.py`.

[Approximating a color by pairs](pair-approximation.md#lemma) shows that at 39 points a nonstar with no transversal pair either has size at most 9232 or has a point missed by at most 68 members. [Two counting rules](pair-approximation.md#two-counting-rules) control the number of covers of a graph from its edge count and maximum degree, and of a bounded-rank family from its number of transversal pairs. Run `python3 -B pair_approximation.py`.

[Buying pairs at 39 points](thirtynine.md#result) excludes all twelve remaining profiles at 39. We may add the extensions of selected pairs after applying the class bounds. This works whenever the remaining argument only counts incidences. Run `python3 -B thirtynine.py`.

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

[The cost of sharing a triple](six.md) proves exact unmarked distances **30 at nine points and 27 at ten**, with no class restriction. Run `bash replay27.sh` for the finite checks. The same note includes all-order restricted results for diversity eight and for common triples. The search in `seek27.cpp` is heuristic.

[Exact loss at nine with all marks](marked-nine.md#theorem) gives **30** even for arbitrarily many mark units. The [short proof](marked-nine.md#zero-or-one-mark-unit) also recovers the unmarked theorem using just 24 final vertex-cover tests after generating the large families.

[Exact loss at ten with all marks](marked-ten.md#theorem) gives **27** for every point-weight vector and hence every fold $4q-3$ there. [Selecting by residual demand](marked-ten.md#selecting-a-color-by-the-number-of-memberships-it-still-supplies) forces large families even after earlier colors have been paid. [The last color](marked-ten.md#one-and-two-units) reduces to vertex cover with a budget for repeated demands. Run `bash replay27.sh` for the full chain.

[Four colors on eleven points](eleven.md#theorem) have maximum union **303**. The [large-family generator](eleven.md#all-large-nonstars) permits a transversal triple for the second family. [Finishing with two colors](eleven.md#finishing-with-two-unrestricted-colors) works on any remaining demand by vertex deletion to a bipartite graph. Run `leancap-run bash replay11.sh`.

[One-exception classes at eleven](high-eleven.md#proposition) limit a first failure to mass **one through three** at this order. [Two different centers](high-eleven.md#two-finite-tests) of size-101 classes plus two arbitrary colors leave at least 30 sets unserved in the unmarked case.

[Pricing the exceptions](signed-eleven.md#proposition) reduces the first failure at eleven to **one or two units**. At any order and rank a [collection of priced sets](signed-eleven.md#a-price-certificate-for-any-number-of-exceptions) can prove that no number of one-exception classes improves the total on that collection over the corresponding stars.

[One mark at eleven](one-eleven.md#theorem) gives **27**. The [partial placement bounds](one-eleven.md#bounds-during-placement) test degrees, pairs and the loss after relaxing one color to a star. Run `leancap-run bash replay11.sh` for the eleven-point checks. Two mark units at eleven and orders **12–18** remain.

[Three marked points at order twelve](trace-bound.md#exact-price-for-three-marked-points) gives the exact single-demand price $4+W$ for arbitrary masses on at most three points. Pair lists force a common name. [Mixed triples](trace-bound.md#two-colors-cannot-cover-the-unmarked-sets) force a two-coloring of a graph containing an odd cycle if two names cover the ordinary slice. [Global palette equality](trace-bound.md#why-the-orientation-exists) excludes the remaining choices. Run `python3 -B trace_bound.py` for the paths, [six-trace regression](trace-bound.md#minimal-six-trace-obstruction-to-local-orientation-sufficiency) and orientation bound.

[Shared transversals](layers.md#an-exact-sum-of-matchings) price interchangeable colors on any bipartite conflict graph with unequal integer demands. [Deleting a mark](layers.md#erasing-a-mark-without-increasing-any-loss) preserves every individual loss when the opposite side fits the remaining colors. [A ten-point calculation](layers.md#a-marked-calculation-at-order-ten) raises a one-color bound of 15 to an exact 37 for fixed outer data. Run `python3 -B layers.py`. Distinct eligibility sets still require a joint allocation.
