# When a simultaneous comparison is a mixture of paths

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Maximum-cut alternative](Apex-Cuts.md) · [Boolean cube prices](Boolean-Flow-Prices.md) · [Johnson layer prices](Signing-Costs.md) · [Beyond circular partitions](Beyond-Intervals.md#an-obstruction-in-every-rank)

The same obstruction separates three simultaneous tests from the path versions of those tests. For each one, equality of an odd-circuit packing bound is **equivalent** to a path decomposition of the edge weights. A gap requires an odd $K_5$ minor in the positive support. There is no converse from the mere presence of a minor for a particular weighting.

## The packing test

In a finite signed graph an edge requests agreement or disagreement of its ends. A circuit is odd when it has an odd number of disagreement requests. Use nonnegative real edge weights $w$. Put
$$
 R=\min_z\sum_e w_e[ z\text{ violates }e ],\qquad
 P=\max\left\{\sum_C y_C:\ y\ge0,\ \sum_{C\ni e}y_C\le w_e\right\}
$$
where $z$ is a bit assignment and $C$ ranges over odd circuits. Always $P\le R$. In fact $R$ is the minimum weight of an edge set meeting all odd circuits. Violations form such a set, and on deleting any such set one can propagate bits consistently on what remains, using path parity.

Use the minor convention of [Geelen and Guenin, *Packing odd circuits in Eulerian graphs*, pp. 281–283](https://www.math.uwaterloo.ca/~jfgeelen/Publications/even.pdf#page=2). One may switch requests across a cut, delete edges, and contract agreement edges. Odd $K_5$ has disagreement on all ten edges. By their Theorem 1.2 and Corollaries 1.3–1.4, if there is **no odd $K_5$ minor** then $P=R$, with half-integral packing for integral capacities and integral packing if every weighted degree is even as well. For real weights the equality follows by approximating from below by rational weights on the support, using continuity of $R$. Only the positive support matters.

**Simultaneous saturation.** Suppose a list of distinguished assignments all attain $R$ and each edge is violated by some distinguished assignment. Then $P=R$ if and only if
$$
                 w=\sum_C y_C\,\mathbf1_C,\qquad y_C\ge0,       \tag{1}
$$
using just circuits on which **every** distinguished assignment has exactly one violation.

Indeed test any packing of value $R$ with one distinguished assignment. Every packed circuit uses at least one violation and all violations together cost just $R$. So every positive circuit uses exactly one and every violated edge is saturated. Repeat with every assignment, using the same packing. Conversely test (1) against any distinguished assignment to recover total mass $R$.

There is a useful strict version. Let $c_e$ be any prices, and suppose each of the specified circuits has cost at least $b$. Any system costing less than $bR$ has $P<R$, hence needs the minor. If the weights are normalized to $R=1$, this is a linear comparison with convex combinations of circuits.

## The disjointness graph and its extra vertex

Put a disagreement request on every edge of the [graph with extra vertex](Apex-Cuts.md#the-dichotomy). The point assignments put a point's rows on the same side as $\infty$. Each edge has a point violating it. Apply (1).

A circuit avoiding $\infty$ has length $2p+1$. Each point selects nonadjacent vertices and leaves one edge uncovered, so selects exactly $p$ vertices. The sets are the $p$-windows in an [all-low circular partition](Balanced-Row-Graphs.md#defect-one-is-a-circular-partition), with a nonempty block of points omitted from each edge. Conversely each such partition gives one of the required circuits. With the edge costs there, its price is $n-(2p+1)$ since each point violates once.

A circuit through $\infty$ has form $\infty,A_1,\ldots,A_{2p},\infty$. A point in neither endpoint gives a single consecutive pair of zeros and otherwise alternation, with the bit at $\infty$ equal to one. A point in an endpoint gives a single consecutive pair of ones at that end, and otherwise alternation. It cannot occur at both ends. In either case the point occurs $p-1$ times among $A_2,\ldots,A_{2p-1}$. But these rows split into $p-1$ disjointness edges, so **every** such edge would have complementary ends. Low sets forbid this, giving $p=1$. Conversely every triangle through $\infty$ works, and it costs $n-2r-1$.

Thus $P=R$ exactly for mixtures of all-low partitions and triangles through $\infty$. For the associated row weights $q_A=\deg_{\rm ord}(A)-w_{\infty A}$, a partition gives twice each window and a triangle gives zero. In the absence of a partition of rank greater than $r$, any strict maximum-cut proof needs an odd $K_5$ minor. Such a proof also needs a packing gap for **every** maximum-cut representation of its row measure. In particular the [optimal measures outside the signed partition cone](Beyond-Intervals.md#an-obstruction-in-every-rank) force a gap even when a different measure on the cut might admit a cyclic proof.

## The Johnson layer and comparisons on arbitrary pairs

Use [agreement and disagreement comparisons](Signing-Costs.md#comparisons-can-be-made-on-any-pairs) between $m$-sets of $2m$ points. Replace each agreement by a shortest Johnson path to the other set and each disagreement by one to the complement of the other set. Assume each point assignment minimizes payment. Identify repeated labels up to complementation with their bits related accordingly. This can only increase the minimum and still allows the point assignments, so the minimum stays fixed. Comparisons of length zero are now automatically satisfied. Alternatively one may keep the original graph whenever all comparisons have positive length.

On an odd circuit follow these paths, complementing the next segment whenever the current orientation is reversed. The result goes from a set to its complement. Each point moves once for each violated comparison of its assignment. Therefore every circuit in (1) is precisely a shortest path to a complement after expansion. Conversely such an expansion gives one violation per point. For actual edges on the Johnson graph modulo complements every geodesic to a complement projects to a circuit, since no shorter segment repeats a vertex even up to complementation.

It follows that a strict cost below three for a signing with no one-change geodesic requires an odd $K_5$ minor. This holds for the original comparison graph before expanding and for the expanded support separately. For instance a graph of at most four comparison vertices cannot provide such an improvement. The [five-center rule](Signing-Costs.md#complete-graphs-and-balanced-measures) uses exactly the first possible minor.

## The full Boolean cube and signed circular partitions

Take [cube weights](Boolean-Flow-Prices.md#the-cube-optimization), merging complementary edges by adding their weights and reading them as signed comparisons on representatives of complementary pairs. Thus $R=1+c$, where $c$ is the outflow at the empty vertex. By (1), $P=R$ precisely for mixtures of cube geodesics to antipodes. Each unit of such a geodesic puts weight $1/2$ on every traversed edge and its complementary edge in the full cube.

Here is the exact meaning after taking divergence. Repeat the path, complemented, in a second half turn, giving a closed sequence of $2n$ steps. Divide the sequence into maximal consecutive runs of insertions and of deletions. The second half reverses the directions of the first. Thus from one run boundary to its antipode there are $2p+1$ whole runs, and each point moves in just one of them.

If $p=0$, the path in suitable phase is a maximal chain. It contributes one to $c$ and nothing elsewhere except at the full vertex. Otherwise in the doubled sequence there are $2p+1$ valleys and the same number of peaks. The valleys have divergence one each, the peaks minus one each. The peaks are the complements of the valleys. To see the partition directly, record the valleys in time order. Each point is inserted in one run and removed $2p+1$ runs later. It is therefore present at $p$ consecutive valleys. Grouping the points by their insertion run gives $2p+1$ nonempty groups, and the valleys are exactly the unions of $p$ consecutive groups. Conversely use such a partition, inserting the next group and removing the oldest one throughout a traversal of its windows. After $2p+1$ runs the result is the complementary sequence. Inside each group use the same order at both occurrences. This realizes the partition by one cube geodesic.

Consequently the row measures of defect one admitting a cube lift with $P=R$ are **exactly** the signed mixtures of circular partitions with cancellation allowed across arbitrary orders. The non-chain part has total mass one. In the reverse direction any such mixture giving the permitted divergence signs is a feasible lift with $c=0$, since every antipodal signing pays at least one per geodesic. This explains the difference from the extra-vertex test. The latter permits no cancellation at nonpermitted rows.

In particular the optimal examples from [Beyond intervals](Beyond-Intervals.md#an-obstruction-in-every-rank) force an odd $K_5$ minor in **every** cube lift, even with arbitrary correction at the empty vertex. By contrast [on one fixed order](Signed-Intervals-Cone.md#the-cone-identity) every balanced weighting has a lift with zero gap.

## How much weight has to pass through the obstruction?

Suppose there are $n$ distinguished assignments. Let $G$ be the mass in an optimum packing on circuits with one violation per assignment. Every other odd circuit has at least $n+2$ violations in total by parity. The total capacity for those violations is $nR$. Hence
$$
                      P-G\le \frac n2(R-P).
$$
If admissible circuit prices are at least $b$ on the first class and at least $l$ on all odd circuits, $0\le l\le b$, and all edge prices are nonnegative, the full cost $C$ satisfies
$$
    C\ge bG+l(P-G),\qquad
    R-P\ \ge\ \frac{bR-C}{b+(b-l)n/2}\qquad(b>0).                 \tag{2}
$$
For example use $b=3,l=1$ on the Johnson layer in the absence of a one-change geodesic. The second bound uses only that the signs at the ends of the expanded walk are opposite. In the extra-vertex test without a qualifying partition take $b=n-2r-1,l=0$.

Any edge set whose deletion eliminates all odd $K_5$ minors has weight at least $R-P$. Indeed the new minimum is at least $R$ less the deleted weight, and by the packing theorem it can all be packed on the remaining edges. Thus (2) bounds the weight needed to meet the minors, including for systems found by optimizing continuously.
