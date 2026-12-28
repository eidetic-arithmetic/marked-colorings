# Transport of common names by intersections on arbitrary layers

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Central component](Core-Transport.md#the-central-high-component-always-exists) · [Boolean flow prices](Boolean-Flow-Prices.md#signed-comparisons-in-arbitrary-layers) · [Balanced graphs](Balanced-Row-Graphs.md#the-price-test)

For any width, losing a common name can be charged to a comparison at which that name occurs at **both** ends and is absent on their intersection. We give a rule for adding low rows to an existing comparison system. The new rows have known equal point loads. Several starting lists can use the same system, and the additions can cancel coefficients of the wrong sign. The starting lists can themselves be fractional.

Let $n=2k+h$, $h\ge1$. Throughout the band $k\le |S|\le n-k$ choose one low member of each complementary pair, with all $k$-sets low. Call the other members high. We use increasing self-dual bit functions $f$ on the entire Boolean lattice. Every intersecting selection of low rows extends to such a function.

## Starting lists and a unit of defect

Choose a high $H$ and a finite list of low $S\subset H$ with positive weights $a_S$. Require
$$
             \sum_{S:\,x\notin S}a_S=1\qquad(x\in H),\qquad
             q=\sum_S a_S .
$$
Thus the omitted parts fractionally partition $H$. Append the low row $\bar H$ with weight $q-1$. Every point has weight $q-1$ on the resulting rows and the total weight is $2q-1$. This adds one unit of defect. Its excess above the point load on a name $f$ is
$$
     J(f)=\sum_S a_S f(S)-(q-1)f(H)
         = f(H)-\sum_S a_S(f(H)-f(S)).                            \tag{1}
$$
In particular $J(f)\le1$. In the ordinary case of a partition into $q$ nonempty parts, positivity requires the name on every listed row $S$. Given a saving with low demands $u(S)-r$, high caps $u(H)-r-1$ and total mass $u(N)-2r-1$, summing (1) gives
$$
                          \sum_f z_f J(f)\ge q-1-r .
$$
Here $z_f$ is the mass of that name. In particular every inclusion-minimal high $H$ gives at least $|H|-k$ units at the last residue, using all its facets. This argument uses the palette bounds in the band alone.

## Forcing a lost intersection

For a pair $A,B$ put
$$
        M_{A,B}(f)= f(A)f(B)-f(A\cap B).
$$
This is a nonnegative bit. Fix any selected pairs, and let closure allow passage to supersets for free and passage from two sets to their intersection for a selected pair. Stop on obtaining disjoint sets. If every sublist of the $S$ obtained by omitting weight **less than one** closes to disjoint sets, then
$$
                    J(f)\le \sum_{\text{selected } A,B} M_{A,B}(f).       \tag{2}
$$
Indeed when $J(f)>0$ the active sublist qualifies. If every bit on the right vanishes, membership propagates through closure, a contradiction. A selected pair needs to be counted only once regardless of how often it is used. Averages of successful choices also give (2). The test is never empty if all pairs are available, since the active sets have empty total intersection by the fractional partition equations.

There is a useful path version when all facets of $H$ are low. Start with the facets of $H$ and take **any** walk on nonempty sets, beginning at $H$ and ending at $Y$ with $|H\cap Y|\le2$. Insertions require no pair. On a deletion $U\to U-x$, select
$$
                        (U-x,U-i)\qquad(i\in U-x).                \tag{3}
$$
The closure contains every facet of the current set. An insertion gives this by inclusion. On a deletion, intersect the two indicated old facets. At the end choose a facet of $H$ and one of $Y$ disjoint from it, by removing the at most two common points on their respective sides. The path may start and end in different layers, revisit points and ignore the cut on the intermediate sets.

For equal-sized exchanges, insert first and then delete. In (3) the pair obtained by removing the newly inserted point has intersection already available before the step, so it may be dropped. This leaves exactly the transverse comparisons for [the common lists](Core-Transport.md#transport-of-the-common-names).

## Adding the rows without increasing the maximum

Use any finite nonnegatively weighted system of agreement and disagreement requests with minimum payment $R$ attained by all point assignments. Each vertex carries a subset of $N$. Read a comparison as $A,B$, using the complement of the second set when disagreement is requested. Choose a shortest cube path between its readings. Its point costs are unchanged. Each time a path is taken through $A\cap B$, it supplies capacity equal to its weight for the pair $A,B$. The same rule works on disjoint consecutive segments of the path, using the endpoints of the segment. Segments may share an endpoint. A segment through the union supplies capacity on the complementary pair $\bar A,\bar B$.

To see this, the variation of an increasing bit down to the intersection and back up exceeds its endpoint cost by exactly
$$
               f(A)+f(B)-2f(A\cap B)-|f(A)-f(B)|=2M_{A,B}(f).
$$
Complementation gives the union rule. When adding the gains on separate segments we use the triangle inequality between their endpoints. Give each cube edge the total weight of its traversals and average with the complementary reversal, which preserves the cost of every self-dual function. The total cost on $f$ is thus at least $R+2\sum_{A,B}w_{A,B}M_{A,B}(f)$ where $w$ denotes the supplied capacities. Count the capacities **before** averaging.

As in [the cube test](Boolean-Flow-Prices.md#the-cube-optimization) let $b$ be the divergence after averaging, with all edges read upward. Put $c=b(\varnothing)$, require zero divergence outside the band except at the two endpoints, and put $T=\sum_{L\ {\rm low}} b(L)$. The low coefficients need not yet be positive. Write $d_0=R-c$ and $A_0=(T-d_0)/2$. The cost of an increasing self-dual function is $c+T-2\sum_L b(L)f(L)$ by telescoping. Hence
$$
             \sum_L b(L)f(L)+\sum_{A,B} w_{A,B}M_{A,B}(f)\le A_0.         \tag{4}
$$
The same inequality holds for any system verified directly by (4) with equality at points, $d_0=\sum b-2A_0$.

**Theorem.** Choose starting lists indexed by $j$ and use nonnegative multiples $\lambda_j$ of their inequalities (2), keeping the aggregate coefficients on each pair within its capacity. Add their rows, including the complements of the starting highs, to $b$ with these same multiples. If all final coefficients are nonnegative, this is a balanced measure of load and defect
$$
        A=A_0+\sum_j\lambda_j(q_j-1),\qquad
        d=d_0+\sum_j\lambda_j .
$$
Indeed by (1), (2) and (4), its value on every increasing self-dual function is at most $A$. Every point attains $A$ since the old system is exact on points, which make all the $M$ vanish, and (1) vanishes as well. The defect follows from total weight. When $d>0$ the sufficient strict test is
$$
         T-(2r+1)d_0+2\sum_j\lambda_j(q_j-1-r)>0 .                        \tag{5}
$$
For rational input multiply through by a common denominator and join all disjoint pairs of rows, retaining the given multiplicities. The graph has independence number equal to the scaled load. In particular if $T=(2r+1)d_0$ and the old coefficients are nonnegative with $d_0>0$, **one** successful list with $q>r+1$ using only pairs of positive capacity is enough. Use any sufficiently small positive multiple. Equality systems can be added before making the test.

### Charging both sides of one comparison

One need not divide a comparison which pays for a meeting on each of the two complementary sides. For any increasing self-dual bit, $M_{A,B}$ and $M_{\bar A,\bar B}$ cannot both be one. If a given construction proves (4) with their **sum** at coefficient $w$, the available capacity is $w$ on each side. This happens for a segment between incomparable readings taken through a lower bound on *both* intersections by row prices. Indeed
$$
           1-f(A\cap B)-f(\bar A\cap\bar B)-|f(A)-f(B)|
                 = M_{A,B}(f)+M_{\bar A,\bar B}(f).
$$
A comparison with that upper bound contributes $w/2$ for each side in the normalization of (4), since the cost is divided by two. By contrast, a segment routed only through $A\cap B$ in (4) gives $w$ on that side and provides no such guarantee for the other side.

For instance take the signed edges of the [middle-layer test](Signing-Costs.md#three-is-the-strict-threshold), with minimum $R$ and cost $W$ on the specified high side. On an agreement between adjacent highs $A,B$ use $f(A)+f(B)-2f(A\cap B)$. On an opposite-color step use the last displayed upper bound. Replacing high bits by one minus the complementary low bit gives (4) with
$$
        d_0=R,\qquad A_0=((2m-1)R-W)/2 .
$$
This is half the weighting of [the quantitative high-set construction](High-Cut-Metric.md#prices-above-the-minimum-still-give-balanced-graphs). At $r=m-2$ the initial margin is $(3R-W)/2$. Each list of all facets adds one per unit to the margin. Thus the alternate normalization recovers [the transverse load inequality](Core-Transport.md#a-strengthening-of-the-signed-cost-test) and converts it directly to a balanced graph.

## A family at equality in every rank from three

Here is a direct construction with $m=k+1\ge4$. It illustrates the conversion at equality, without requiring that any of the other tests fail. Distinguish three points $p,z,w$ in a ground set of size $2m$. Use a walk of $m$-sets containing $p$ and omitting $z,w$, with the two ends meeting in two points. For example start with any such set, retain $p$ and one other point and exchange all the others for the remaining available points in any order.

Declare an $m$-set omitting $z,w$ high precisely when it contains $p$. At each step $X\to Y=X-x+y$, declare $L=X-x+z$ low. These prescriptions are consistent with complementation since the extra low sets all contain $z$ and omit $w$.

For each $i\in X\cap Y$ start a geodesic as follows.
$$
                   L,\quad Y,\quad Z=X+y-i.
$$
The exchanges are $z\to y$ and $i\to x$. Finish at $\bar L$ by removing the remaining points of $L$ and inserting the missing points of $\bar L$, putting $w$ last and removing $p$ before that last exchange. This is possible since either $i=p$ or at least two exchanges remain. The initial step changes from low to high. Among the interior sets, all of which omit $z,w$, exactly the departure of $p$ changes color. The final step goes from low to high. Thus every one of these geodesics costs exactly three.

Give each geodesic weight two. Their sum has minimum $R$ equal to twice their number, attained by every point. Each required transverse pair $Y,Z$ has capacity at least one, including when the two signs differ. Use (3) and add all facets of the initial set and $m-1$ copies of its complement. The result has
$$
                 d=R+1,\qquad A=(m-2)R+m-1,\qquad A-(k-1)d=1.
$$
Replacing each point by any nonempty block gives the same result at any width $h\ge2$. Use inverse images of the sets under the block map. Point columns repeat, all set operations are preserved and every chosen row and its complement still have size at least $k$. The starting omissions are now entire blocks. This direct lifting needs no readjustment of the weights.

[The replay](meet_transport.py) constructs the graphs for $3\le k\le 50$ and checks the capacity, incidence and load calculations. It checks the maximum intersecting weight directly at rank three.
