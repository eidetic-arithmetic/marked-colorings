# Five high balls at every rank from three on

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Signing costs](Signing-Costs.md#complete-graphs-and-balanced-measures) · [Quantitative construction of a balanced graph](High-Cut-Metric.md#prices-above-the-minimum-still-give-balanced-graphs) · [Optimal shadow test](Weighted-Cuts.md#a-shadow-test-on-two-extra-points)

Let $k\ge3$, $m=k+1$ and $|N|=2m$. Here is a partial specification of the middle layer which excludes **every marked saving**, independent of all the unspecified signs. It separates the strict price test from the optimal shadow test on a specified family. It also gives a direct construction of simultaneous comparisons using just five sets.

## The test

Choose five $m$-sets $X_0,\ldots,X_4$ so that every point occurs in two or three. Give them nonnegative integral radii $r_i$. Suppose
$$
             |X_i\cap X_j|-r_i-r_j\in\{1,2\}\qquad(i\ne j).       \tag{1}
$$
Require the closed Johnson balls $\mathcal B_i$ of radius $r_i$ about $X_i$ to be high, that is, on the small-palette side. These requirements are consistent since the distance from $X_i$ to $\bar X_j$ is $|X_i\cap X_j|$ for $i\ne j$. For $i=j$ one also needs $2r_i<m$, which we impose.

**Theorem.** The specified high sets and the site demands alone give a balanced row graph of ratio $k-3/4$, hence the full marked lower bound. For the construction it suffices to require the initial $r_i$ exchanges and final $r_j$ exchanges of **one** geodesic from $X_i$ to $\bar X_j$ to stay high and low respectively, including the endpoints, for each of the ten pairs. Each path may be chosen independently.

On a full cut, each such path has exactly one change, since the unaccounted portion has length one or two with opposite signs at its ends. The five branches therefore give cost ten with minimum four in the [complete graph test](Signing-Costs.md#complete-graphs-and-balanced-measures).

More explicitly, take the high prefix and the complemented low suffix of each path. Give their edges weight one on the near list. The last high prefix set and the complement of the first low suffix set meet in one or two points. Give that pair weight one on the far list. Add weights on repeated occurrences. Every bit assignment on the high sets pays at least four for agreements requested on near pairs and disagreements requested on far pairs. Indeed each equal pair of center bits costs at least one, and a split of five bits has at least four equal pairs.

Each point assignment pays exactly four. On a given path, after undoing complementation on the suffix, its cost counts the steps at which the point changes, treating the unaccounted portion as one step. This is one for equal center bits and zero otherwise. Every point splits the five vertices two against three. Thus $R=4$ and $W=10$ in [the row construction](High-Cut-Metric.md#prices-above-the-minimum-still-give-balanced-graphs), giving
$$
                    A_*=8k-6,\qquad d_*=8.
$$
The two units of strict margin $A_*-(k-1)d_*=2$ use only the exposed high sets.

## Why the optimal shadow test can fail here

Suppose in addition that
$$
       d(X_i,X_j)\ge r_i+r_j+2\quad(i\ne j),\qquad
                         2r_i\le m-3.                           \tag{2}
$$
Use just the high sets $\bigcup_i\mathcal B_i$ and their site faces. There is no Johnson edge between two balls. Within a ball every two middle sets share at least three points, so all their $k$-faces together form an intersecting family. The five families of sites are disjoint as families since a shared face would give distance at most one between balls.

The [shadow inequality](Weighted-Cuts.md#a-shadow-test-on-two-extra-points) would put zero weight on every site with empty shadow. On each of the five families the site weight would be at most the high weight in its own ball. Summing would give $k+1\le k$. Thus no optimal shadow proof is available on these sets. Nor can the exposed high sets alone contain a monochromatic geodesic of length $m-2$. The conclusion is about the specified high sets. An extension to the whole middle layer can make other proofs available.

## Realization in every rank

Use five vertices and a loopless multigraph with $2m$ edges, one point for each edge. All vertices have even degree and all edges lie in one connected component. Read an Euler tour, marking its edges alternately plus and minus. There are $m$ of each sign. At each vertex $i$ of degree $2d_i$ there are $d_i$ incidences of each sign, since the tour has even length.

A plus point belongs just to its two endpoints. A minus point belongs to the other three vertices. Write $X_i$ for the resulting set at $i$, and $t_{ij}$ for edge multiplicities. Then
$$
                 |X_i|=m,\qquad
                 |X_i\cap X_j|=m-d_i-d_j+t_{ij}.               \tag{3}
$$
Indeed the common plus points come from edges $ij$ and the common minus points come from edges missing both ends. Every point has the desired multiplicity.

For $m\ge5$ with $m\ne7$, distribute $m-5$ as evenly as possible among the five nonnegative radii. Put
$$
                 t_{ij}=m-4-2(r_i+r_j) .
$$
To see nonnegativity write $m=5s+q$ with $0\le q\le4$. There are $q$ radii $s$ and $5-q$ radii $s-1$. For two smaller radii the multiplicity is $s+q$, for one of each $s+q-2$, and for two larger ones $s+q-4$. In cases where the respective pair exists these are nonnegative, with the exception $m=7$ already set aside. The smaller vertices are joined to one another and to every larger one, except that at $m=6$ the sole larger vertex is isolated. The degree of $i$ is $2(m-3-3r_i)$, and the edge count is $2m$. Formula (3) gives
$$
        |X_i\cap X_j|=2+r_i+r_j,\qquad
        d(X_i,X_j)-(r_i+r_j)=t_{ij}+2.
$$
The radius bound in (2) follows from $r_i\le\lfloor m/5\rfloor$.

Two small multigraphs complete the construction.

* At $m=4$ use a quadrilateral with single sides and doubled diagonals, leaving the fifth vertex isolated. Take all radii zero. The intersections have size one on sides and two on all other pairs.
* At $m=7$ take three vertices of radius one and two of radius zero. Double every edge except those inside the triple, which are omitted. The intersection sizes are three inside the triple and across the split, and one inside the pair.

Both satisfy (1) and (2). The construction uses no assumptions on the location of the remaining high sets.

## Construction and replay

Run `leancap-run python3 -B five_high_balls.py`. The
[construction](five_high_balls.py) produces the centers, takes
the exchanges in increasing order on both lists and builds the
weighted low rows. It checks all point loads and defects at
$3\le k\le100$. For $3\le k\le9$ it also maximizes the
intersecting weight independently by branching on rows and
charging the cheaper member of each matched disjoint pair. The
seven maxima are $18,26,34,42,50,58,66$.

## What remains

The conclusion is conditional on the ten comparisons. Even the high balls can be replaced by just their ten initial and final path segments. A general existence argument must also handle cuts on which no such configuration occurs. For example if all high sets contain one fixed point, that point could not occur in two or three centers. Such a cut instead has a one-change path. The open issue is a general selection principle covering both types.
