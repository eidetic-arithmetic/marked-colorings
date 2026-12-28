# The common-minimum cone on the projective binary cube

**Jason Gray and Nick Etz**

Research, construction and checking assisted by OpenAI models.

[Product of blocks](Block-Signings.md#any-number-of-blocks) · [Odd-circuit packing](Odd-Circuit-Packing.md#the-packing-test) · [All minimum supports](Petersen-Support.md#the-support-theorem)

The local problem at an orientation cell has a sharp change in dimension four. We determine the whole cone in that dimension and sharp support sizes in arbitrary dimension. Run `python3 -B projective_cube_dd.py` and `python3 -B verify_projective_cube_examples.py` with assertions enabled. Both use only the standard library.

Write `V = F_2^d / <(1,...,1)>` and let `g_i` be the image of the i-th coordinate vector. Label the representatives by integers 0 through `2^(d-1)-1`. The edge `(a,b,i)` comes from adding `g_i`. Its payment under a signing `s` is one when `s(a) XOR s(b) XOR [i=d-1]` is one. The cone consists of nonnegative edge weights with common directional total R and payment at least R under every signing. Its slice `R=1` is a polytope. A geodesic ray has unit weight along an antipodal geodesic using each direction once.

## Exact classification in dimension four

There are 56 extreme rays, namely 24 geodesics and a single orbit of 32 split odd $K_5$ rays. An unnormalized representative of the latter has `R=4` and weights `(2,1,1,0,1,0,1,0,2,1,1,2,1,1,1,1)` in sorted `(a,b,i)` order. Its three doubled edges are 01, 25, and 37. Switching vertex labels by `(0,0,1,1,1,0,0,1)` makes those three agreements and the other ten edges disagreements. Contracting the three agreement edges gives the signed $K_5$ with every edge a disagreement.

The cone has dimension 13 and 64 facets. Sixteen are nonnegativity inequalities. The remaining 48 are precisely the payment inequalities of signings that pay on six edges. Their two cube orbits have sizes 16 and 32.

[projective_cube_dd.py](projective_cube_dd.py) first checks that the 56 candidates have span 13 and satisfy all input inequalities. It identifies a linear functional on that span by its integer evaluations on the candidates. The cone dual to the candidate cone imposes nonnegativity of each such evaluation. Start with a basis of 13 candidate rays and compute the corresponding simplicial dual cone by signed cofactors. Impose the other 43 evaluations one at a time. For a positive and negative crossing pair, the union of their positive supports describes their smallest common face in the old cone. This face has dimension two precisely when no third old extreme ray belongs to it. Cross only those pairs and retain the old nonnegative rays. The insertion order only affects intermediate sizes.

The replay checks that each resulting dual ray is a positive multiple of an input inequality, which proves that the candidate cone contains the desired cone. Individual feasibility proves the reverse inclusion. The active evaluation inequalities at each candidate have rank 12, so all candidates are extreme. The exact run used 3,163,862 adjacency tests and peaked at 2,618 dual rays.

For a description of the two assignment orbits, start from any coordinate signing, which pays on the matching of that direction. Flipping one vertex gives 32 distinct six-edge signatures. Flipping two adjacent vertices across an edge outside the paid matching also gives six paid edges, with 16 distinct signatures. The quotient by overall complementation preserves the parity of the number of flips, so the groups are disjoint. Together they exhaust the 48.

## Deletion projects onto the lower polytope

Deleting a coordinate projects V onto the lower projective cube. Discard edges of the deleted direction and sum the weights of edges projecting to the same lower edge. Directional totals are preserved, and every lower antipodal signing pulls back to an antipodal signing that pays nothing in the deleted direction. Thus feasible weights project to feasible weights.

For surjectivity take any lower feasible weights and an antipodal signing of payment R, for example a coordinate signing. In the unquotiented lower cube pair every x with the new coordinate `s(x)`. Since the signing is antipodal, this defines a lift of projective vertices and their two-sheeted covers. Route each lower edge between lifted endpoints along a shortest cube path. It uses the old direction once and uses the new direction exactly once when the edge pays under s. Add the lower edge weight to each traversed edge. The old totals are preserved and the new total equals R. For an arbitrary upper antipodal signing, its restriction to lifted endpoints is a lower antipodal signing. An edge that pays at its endpoints costs at least its weight along the routed path. Summing over paths proves upper feasibility. The weights project back to the original point.

Consequently the fiber of each lower vertex is a nonempty face and contains an upper vertex. A geodesic projects to a geodesic. In particular, a nongeodesic extreme point of dimension four lifts to an extreme point in every higher dimension.

## Dimension-five local and deletion tests are insufficient

On dimension five take unit weights on the sorted triples
```text
(0,4,2) (0,8,3) (1,3,1) (1,14,4) (2,3,0)
(2,13,4) (4,6,1) (6,14,3) (8,9,0) (9,13,2)
```
and zero elsewhere. All five directional totals are 2. All 680 distinct one- and two-vertex flips of coordinate signings cost at least 2, as do all signings of each of the five coordinate-deletion projections. Yet the signing with ones at vertices 1, 2, and 3 pays zero. See [the data](projective-cube-five-local-projection.json) and [integer verifier](verify_projective_cube_examples.py).

## An extreme Petersen ray with no extreme coordinate deletion

In dimension five represent the ten two-subsets of the coordinates by their bit strings in $V$. Two such vertices are adjacent when their subsets are disjoint. Their edge direction is the unique omitted coordinate. The resulting Petersen graph has cycles `A_i={i,i+1}` and `B_i={i,i+2}`, indexed modulo five, with the matching `A_i B_(i+2)` between the cycles. Give the five matching edges weight 2 and the ten cycle edges weight 1. Each direction has one matching edge and two cycle edges, hence R=4.

Switching by the parity of the displayed four bits makes every edge in the projective cube a disagreement. Switch all vertices of one of the two cycles once more. The matching now consists of agreement edges and the two cycles remain disagreement edges. If a signing pays on a matching agreement, flip one of its endpoints. This removes a payment of 2 and increases the contribution from its two incident cycle edges by at most 2. Matchings are vertex disjoint, so every signing can be changed to one constant on each matched pair without increasing cost. Contracting those pairs gives all-disagreement $K_5$, whose minimum payment is 4 from a 2–3 split. This proves feasibility and identifies ten tight signings.

For extremality, any element in a feasible decomposition has support confined to the Petersen edges and all ten 2–3 split inequalities tight. Let `x_ij` be its cycle-edge weights after contraction, W their sum, and `d_i` their weighted degrees. The split having `{i,j}` on one side gives
```text
x_ij + sum(x_uv for {u,v} disjoint from {i,j}) = R
2 x_ij = R - W + d_i + d_j .
```
Sum the latter over j distinct from i to get `d_i=2W-4R`. Summing over i gives `W=5R/2` and therefore every `x_ij=R/4`. Each matching edge must have weight R/2 by the common directional totals. Thus the ray is extreme.

When one coordinate is deleted, the four two-sets containing that coordinate descend to singleton representatives. The six remaining two-sets descend to three classes, each consisting of a set and its complement among the four surviving coordinates. The surviving support joins each singleton to exactly one representative in each of the three classes. The projected support is $K_{4,3}$ with twelve edges. The dimension-four classification gives only support sizes 4 and 13 for extreme rays. Thus no deletion projects this extreme ray to an extreme ray. In particular, successive lifts from extreme points in lower dimensions do not yield all extreme points if each lift is required to project to its starting point. This does not classify all extreme rays in dimension five.

## A sharp support bound independent of dimension

Use the [signed odd-circuit packing theorem](Odd-Circuit-Packing.md#the-packing-test) in the following form. A signed graph with no signed odd $K_5$ minor has equality between the minimum weight of an odd-circuit transversal and the maximum fractional odd-circuit packing with those weights as capacities. The transversal optimum also equals minimum signing payment. A payment set meets every odd circuit, and after deleting any transversal the remaining balanced graph admits a signing that pays only among the deleted edges.

Every odd circuit in the projective cube uses every direction an odd number of times. The endpoint in the unquotiented cube is antipodal, so its coordinate displacement is the all-ones vector. Suppose feasible weights have a positive support without a signed odd $K_5$ minor. Pack odd circuits to value R by the packing theorem. Each direction has capacity R, so every positively packed circuit uses each direction exactly once and the packing saturates the weights. Thus the weights are a nonnegative combination of geodesic rays.

A nongeodesic extreme ray must therefore have a signed odd $K_5$ model in its positive support. Choose five disjoint connected branch trees, switched to agreements, with a disagreement link for every pair. Every odd-circuit transversal must delete at least three edges of the model. Indeed, deleting at most two model edges damages at most two branch trees or links. Discard damaged branches and their links. If two branches were damaged, the remaining three support a triangle of intact links. If one branch was damaged, at worst one link is missing from a $K_4$. If all branches are intact, at worst two links are missing from a $K_5$. In every case an intact triangle lifts to an odd circuit.

The edges of a given direction form an odd-circuit transversal, so each direction has at least three edges of the model. This proves that every nongeodesic extreme ray has support at least `3d`. At equality, all support edges are in the model. No branch tree can contain two edges of one direction, since deleting all three edges of that direction would damage at most two branches or links. There can be at most two links of one direction, since $K_5$ minus three links still contains a triangle. If there are two, they form a matching on the four branches apart from the branch of the third edge. Otherwise deletion leaves a triangle.

The bound is attained for every `d>=5`. Partition the coordinates into five nonempty blocks. Embed the Petersen vertices as strings constant on each block and replace every supported edge by a path flipping the block for its base direction once, in a fixed order. Copy its weight to every edge of the path. The path interiors are disjoint in the projective cube. A nonconstant block identifies the base direction, the other blocks identify the base edge up to complement, and distinct positions along a path cannot be antipodal. Each direction then has three edges of weight 1, 1, and 2. Every signing restricts to a base Petersen signing, with at least one payment on every path whose endpoints demand payment, so the new weights are feasible.

The lifted ray is extreme. On the base Petersen graph, choose a coordinate signing that pays on a particular base edge $e$. It is tight and can be extended through every path with just one payment on each path whose base edge pays, and zero elsewhere. In a feasible decomposition all such extensions stay tight. Moving the unique payment on the path for $e$ from one edge to another shows that the weights on that path are equal in every summand. Apply this to every base edge. Reduce each summand to its resulting constant path weights. The directional totals and feasibility transfer to the base, since each base signing has an extension with exactly its base payment. Extremality of the Petersen ray now proves extremality of its subdivision ray.

The [integer verifier](verify_projective_cube_examples.py) additionally checks feasibility and exact active rank of these rays for d=5,6,7. The tight ranks are 14, 17 and 20. [The equality case](Petersen-Support.md#the-fifteen-weights) identifies all the minimum-support exceptions in the higher dimensions.
