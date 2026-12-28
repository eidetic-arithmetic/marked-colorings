# Classification of the smallest obstructions to a path mixture

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Odd circuits](Odd-Circuit-Packing.md#the-packing-test) · [Projective cubes](Projective-Cube.md#exact-classification-in-dimension-four) · [Johnson comparisons](Signing-Costs.md#three-is-the-strict-threshold)

## The support theorem

Consider either of the following systems of nonnegative edge weights with common minimum one.

* The projective binary cube of dimension $d$. Each coordinate is a minimizing antipodal signing.
* The projective Johnson graph of $d$-sets on $2d$ points, $d\ge3$. Each point is a minimizing antipodal signing.

Edges are taken modulo simultaneous complementation of both ends. We call the coordinates or points **directions** in the proof below. Each cube edge is paid by one direction and each Johnson edge by two.

**Theorem.** If a system with at most $3d$ positive edges is not a mixture of geodesics to complements, then it has exactly $3d$ positive edges, $d\ge5$, and its support is a subdivision of the Petersen graph. The weights are constant on each subdivided edge. After suppression of subdivision vertices and switching, all requests are disagreements. Label the ten vertices by the two-subsets of five symbols, with edges joining disjoint pairs.

There is a partition of the directions into five nonempty groups. On each reduced edge the set of directions that pay is precisely the group of its omitted symbol. Along its subdividing path each of those directions pays once. The group sizes in the Johnson case are even. Each path of a given symbol thus flips a single block of coordinates, or exchanges the two halves of a single block of points.

For a fixed such support the feasible normalized weights are the convex hull of

* the twelve unit-weight five-cycles,
* the six systems putting $1/2$ on a perfect matching and $1/4$ on all other edges.

In particular a nongeodesic extreme ray at this size **always** doubles a perfect matching, up to scaling. Both kinds of system lift by copying each edge weight throughout its path. Such extreme rays occur in every $d\ge5$. In dimension four every nongeodesic cube vertex [needs thirteen edges](Projective-Cube.md#exact-classification-in-dimension-four).

## Five branches

Choose a representative of each complementary pair. An edge requests agreement when these choices are adjacent, disagreement when one is adjacent to the other's complement, using the actual edge orbit to distinguish the requests. By the [packing theorem](Odd-Circuit-Packing.md#the-packing-test) a failure of path decomposition gives a signed odd $K_5$ model. Switch the five disjoint branch trees to agreements, with one disagreement link between each two trees.

Each direction must pay on at least three edges **within this model**. Deleting any two or fewer edges leaves an odd circuit. If two trees are damaged, three intact ones are joined by a triangle. If one is damaged, at most one link between the other four is lost. If none is damaged, removing two links from $K_5$ still leaves a triangle. In every case the triangle lifts inside the remaining trees.

Summing over directions now gives at least $3d$ edges. At equality every support edge belongs to the model and every direction pays on exactly three of its edges. Discard isolated vertices. There is no leaf, since its incident edge is paid by some minimum assignment which could improve by flipping the leaf.

Suppress all degree-two strings, using the parity request of each string. No minimum assignment can pay twice on one string, since switching the intervening segment would save both payments. Since every edge is paid by some minimum assignment, all weights on the string are equal. Otherwise moving a payment to a cheaper position would improve such an assignment. Conversely any assignment on the reduced graph extends with a single payment on each path whose request it violates and zero on the others. This proves the exact correspondence of feasible weights, including boundary weights supported on just some of the strings. For the boundary assertion one can still move a payment on a positive edge to a zero edge if one occurs on the same path.

Consider each tree with its four incident half-links. The sum of its degrees minus two per vertex is two. Thus, after suppression, there is one vertex of degree four or two vertices of degree three joined by a central agreement edge, each incident to two links. Call the latter case a split. Each reduced link is still a disagreement.

## Which three edges can a direction pay?

Say a branch is broken if its central edge is paid. Unsplit branches are always unbroken. There must be a broken branch since every assignment on the ordinary all-disagreement $K_5$ pays at least four.

* With one broken branch $i$, the four intact branches have bits split two and two. The other two payments are precisely the two links within equal-bit pairs. Each end of the broken edge must have the opposite bit to both its neighbors on the other branches. Thus these two paid links are prescribed by the grouping of the four links at $i$. Write $M_i$ for that matching on the other four symbols.
* With two broken branches the remaining three form a triangle requiring at least one payment. Thus exactly two of those three have the same bit, and no other link can be paid. At either broken branch the two neighbors of the same bit must use the same end. The free terminal at the other end has the same bit on both broken branches. The link between them would be a further payment, a contradiction.
* With three broken branches no link is paid.

Every one of the ten links must be paid somewhere. Only the first case supplies links, two per split. Hence all five branches split, all five first-case patterns occur, and the five $M_i$ partition the links. Now three broken branches are impossible as well. If the intact branches are $u,v$, their bits are opposite. The matching containing $uv$ belongs to a broken branch, where the two links to $u,v$ terminate at the same vertex. One must be paid.

Label each end of a central edge by the pair of its two neighbors' branch symbols. These are the ten distinct two-subsets. Central edges join disjoint pairs. A link between $i,j$ joins labels $\{j,x\},\{i,y\}$, necessarily disjoint. If $x=y$, the other pairs of $M_i,M_j$ would coincide. This proves the Petersen description.

Each direction now has one of the five three-edge payment patterns. Pattern $i$ pays the central edge at $i$ and the links of $M_i$. In the new labels these are exactly the three edges omitting $i$. Indeed if $uv\in M_i$ and a label on the link $uv$ contains $i$, one of $M_u,M_v$ shares its other pair with $M_i$. Taking the bitwise sum of one assignment of each of the five types gives an assignment paying on every reduced edge, since five is odd and the patterns partition the edges. Switch by this assignment to obtain all disagreement requests.

The five patterns partition the directions into nonempty groups. Along each string the paying points are exchanged exactly once, proving also the parity assertion for Johnson edges.

## The fifteen weights

Let $E_i$ be the three edges omitting $i$. We have reduced the problem in **every** dimension to nonnegative weights on the fifteen Petersen edges, with
$$
         w(E_i)=1\quad(1\le i\le5),\qquad
         \sum_{ab:\,f(a)=f(b)} w_{ab}\ge1
                      \quad(f\text{ any bit assignment on the ten vertices}).
$$
All assignments occur since the ten vertices are distinct and paths have independent interiors. A vertex of this polytope corresponds to an extreme normalized system in the original graph. Weights off the support stay zero in every decomposition. The string argument in the first section gives equality along the strings even in each summand.

Here is the finite calculation. Run `python3 -B petersen_support.py` in this directory. The [integer verifier](petersen_support.py) enumerates the five-edge sets of degrees two on five vertices or of degrees one everywhere. These give twelve cycles and six matchings. The Petersen graph is simple, so a two-regular graph on five vertices is a single cycle. Use the cycle indicators and one plus the matching indicators, with common costs one and four respectively.

The verifier checks all 512 signing inequalities up to reversal. The candidate vectors have rank eleven, the full dimension after equating the five directional totals in the homogeneous problem. The [integer double description](Projective-Cube.md#exact-classification-in-dimension-four) of the dual gives thirty rays by 682 adjacency tests. Every one is proportional with positive factor to an input inequality, and at each candidate the active inequalities have rank ten. This proves the complete vertex list. Each five-cycle is odd and its unit system has directional totals one, so its lift is a geodesic.

## Realization and the price threshold

In the cube partition the coordinates into five nonempty blocks. For each two-subset use the string with ones in its two blocks. For two disjoint pairs use a shortest route from the first string to the complement of the second. Only the omitted block changes, with arbitrary order. The paths have disjoint interiors. A mixed block identifies the symbol, and the four other blocks identify the pair of endpoints up to complementation. Thus the paths give exactly the required support. This includes the [explicit subdivision family](Projective-Cube.md#a-sharp-support-bound-independent-of-dimension).

In the Johnson graph take five nonempty even blocks and halve each. A block bit chooses one of its two halves. Use the same strings, and on a path with a given symbol exchange the two halves of the corresponding block by any matching and order. Again a mixed block and the unchanged bits recover the edge, and each direction has the stated payment pattern. In fact this describes all embeddings obtained in the theorem. On the reduced vertices all points of a given group have the same violation pattern. Their bits therefore agree or are opposite throughout the connected graph. Each point in the group flips on a path for its symbol, while all other points keep their bits along the lifted path. Preservation of cardinality forces equal numbers of the two bit types. After choosing their orientation at one vertex, the two-subset description gives exactly those same violation patterns. The analogous assertion on the cube allows translation of the coordinate bits.

For a target signing sum its changes on each of the fifteen paths to give costs $c_e$. If all the supported geodesics cost at least three, a strict system on this support exists exactly when
$$
                 \sum_e c_e+\min_{M\text{ perfect matching}}\sum_{e\in M}c_e<12.
$$
This can happen. To the two cycles in the [displayed Petersen construction](Projective-Cube.md#an-extreme-petersen-ray-with-no-extreme-coordinate-deletion) give opposite bits. Each unit edge of that construction pays once and each matching edge zero. Extend the signs along paths with no unnecessary changes. The cost is ten, and every odd circuit has at least three changes since contraction of the matching gives the all-disagreement $K_5$. This statement concerns the supported edges. A full cut permits additional paths.
