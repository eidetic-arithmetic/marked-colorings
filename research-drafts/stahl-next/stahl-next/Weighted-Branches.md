# Weighted branch sets and the graph of a best linear certificate

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Linear alternative](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question) · [Odd subdivisions](Balanced-Row-Graphs.md#independent-exchanges-after-one-joint-choice) · [Four branch sets](Six-Exchange-Paths.md)

## A best certificate is a critical facet

Use the disjointness graph on the low sets $\mathcal L$ in the band. A stable set is an intersecting family. In the [minimization defining $\beta$](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question) one may insist on a support of distinct sets whose disjointness graph, after deletion of some edges, is a **weighted critical facet-graph**. The positive integral vertex weights may be taken relatively prime. Every point star is maximum for those weights.

Indeed start with the polytope
$$
       b\ge0,\qquad b(I)\le1\quad(I\text{ stable}).
$$
The point equalities specify a nonempty face. Minimize total mass there and take a vertex of the minimizing face, hence a vertex of the original polytope. On its positive support the incidence vectors of tight stable sets span the whole coordinate space. Otherwise one could perturb both ways in a common null direction while preserving all constraints. Thus they span an affine hyperplane, giving a facet of the stable set polytope of the induced graph. That polytope is full dimensional by the empty set and the singletons. Clear denominators and divide out the common divisor, giving weights $q_v$ and integral maximum stable weight $a$.

Delete edges as long as the maximum weight stays fixed. The old tight sets persist, hence so does the facet. The result is connected. Two or more components would give separate linearly independent equations on its maximum sets. A single vertex would have to contain every point. For an edge alone every point must occupy one endpoint, giving complementary low sets. Thus the connected graph has at least three vertices, positive weights, a facet inequality, and deleting any edge strictly increases the maximum stable weight.

Put $Q=\sum q_v$ and $d=Q-2a$. Then $Q/a=\beta(\mathcal L)>2$. Theorems 2 and 3 and Lemma 1 of [Doignon, Fiorini and Joret](https://arxiv.org/pdf/0809.3724#page=3) give the Lipták–Lovász degree and finite basis theorems and Wolsey's subdivision rule. In particular
$$
                 \deg v\le q_v+d\le2d
$$
with $\deg v\le2d-1$ for $d>1$. At fixed $d$ only finitely many weighted graphs are needed before odd subdivision. In the weighted rule the two new vertices when trisecting an edge have weight equal to its **strength**, the increase of maximum stable weight on deleting that edge. This applies here because both facetness and criticality were retained. Splitting each weight into separate vertex copies gives a different graph to which the unweighted reduction can be applied.

## A direct inequality on the branches

Write $N=[n]$ and take arbitrary low sets $A_v$ at vertices of a finite simple graph. For every edge $vw$ choose an alternating group path of length $2s_{vw}+1$ from $A_v$ to $A_w^c$ as in the [subdivision theorem](Balanced-Row-Graphs.md#independent-exchanges-after-one-joint-choice). For the palettes of a saving one has
$$
             |P(A_v)\cap P(A_w)|
             \le u(A_v\cap A_w)-s_{vw}.                          \tag{1}
$$
The common names are absent at the last visit. They must disappear on a deletion. For a deleted group $D$, the fall in $u(A)-|P(A)|$ is at least one since that step goes from high to low. At most $u(D)-1$ names disappear. The deleted groups partition $A_v\cap A_w$. This gives (1) also for rational masses satisfying the same cut inequalities with gap one.

Choose nonnegative weights $q_v,b_e$. Consider
$$
    f(T)=\sum_{v\in T}q_v-\sum_{e\subseteq T} b_e,\qquad
    R=\max_T f(T),\quad Q=\sum_v q_v .
$$
In the maximum one can forbid the simultaneous selection of endpoints with disjoint labels. Require $f(\{v:i\in A_v\})=R$ at every point $i$. Then a saving necessarily satisfies
$$
                 R+\sum_e b_e s_e\ \le\ r(Q-2R).                 \tag{2}
$$
Indeed the set of branches carrying any one name has score at most $R$. Sum these inequalities over the $U-2r-1$ names. Price the positive terms by the low demands and the negative terms by (1). This gives
$$
        R(U-2r-1)\ \ge\ RU-rQ+\sum_e b_e s_e .
$$
Rearranging gives (2). With equality, every positive-mass name maximizes $f$, the demands on positive-weight vertices are tight, and so is (1) on every positive-weight edge. Thus equalities on several graphs constrain **one** collection of name columns.

For the weighted odd subdivisions above, all internal vertices along a subdivided edge have one weight $b_e$, the strength at its first trisection. Indeed the new edges then have that strength by Wolsey's rule. Subdividing other edges cannot decrease it, since a witness to the increase after deletion extends with the full additional weight from each other subdivision. Nor can it increase, since deleting one endpoint of weight $b_e$ from any stable set after edge deletion restores feasibility. Induct on the trisections. The score on the branches results from optimizing over internal vertices. They contribute $b_e s_e$, less $b_e$ if both ends were selected. Enforce the unsubdivided edges by disjointness. The direct inequality itself needs neither the facet hypothesis nor a classification of the graph chosen.

## What the two-spare order saves

At $n=2k+2$, take all branch labels to be $k$-sets and use only [compatible pairs](Six-Exchange-Paths.md#a-test-using-only-small-branch-sets), meaning the test there succeeds. Thus $s_e=|A_v\cap A_w|$. Summing $f$ over the points gives
$$
                  \sum_e b_e s_e=kQ-(2k+2)R .
$$
Consequently for $r=k-1$ the strict violation of (2) is simply
$$
                                Q>3R.                            \tag{3}
$$
This explains why a large graph with comparable vertex and edge costs can be useful. It suffices to force the optimal score below one third of the total vertex weight while keeping every point optimal.

There is also a direct reading with the original point weights $e_i=u_i-1$. A compatible pair of $k$-sets has palette intersection of size at most $e(A_v\cap A_w)$. Even without an extension to other layers, this follows along the [two-ended recursion](Six-Exchange-Paths.md#testing-an-edge-without-ordering-the-points). A step replacing $x$ loses at most $e_x$ names, by the site demand and the union bound on its high extension. At the disjoint end no common name remains. These are the only palette bounds used by the [wheel construction](Exchange-Wheels.md#the-wheel).
