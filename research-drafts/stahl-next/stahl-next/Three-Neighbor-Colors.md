# Using connected neighborhoods instead of an extra index

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Three residual colors](Three-Residual-Colors.md#initial-ranks) ·
[Two thresholds](Opposite-Slices.md)

## One more unit

In the same marked setting,
$$
                     q\ge 2r-1\quad\Longrightarrow\quad n\ge3r-2.
$$
Indeed suppose $n\le3r-3$. Now $m=n-q\le r-2$ so the
[exterior parity bound](Exterior-Parity.md) and both offsets
still apply. The [three-color calculation](Three-Residual-Colors.md#the-lists-and-four-remaining-names)
through the end of its initial-ranks argument uses only $m<r$,
the two offsets and the lower bound $E\ge-1$. Use that calculation
at the single rank $p=r-1$. This still excludes any surplus
since $p+1>m$.

Take as vertices the choices of $p$ removals and $p$ additions
from the two pools of size $q$. Join choices disjoint in
**both** pools. For each edge we have $d=2p$ and $n-d<r$,
so $E\ge1$. The three colors
$$
       \{P_0\},\qquad \{P_0,Q_0\},\qquad \{P_0,R\}
$$
give a proper coloring by the same distance comparison as
before. Every neighbor of a singleton-colored vertex has
**all lists correct**. Indeed the singleton vertex itself
has correct lists, the two colors differ in just one name,
and any missing name at the neighbor costs one change below
baseline because its index is selected only there.

The neighbors of any one vertex are connected by single
Johnson exchanges: they form a product of the two Johnson
layers on the unused indices. At a singleton-colored vertex
these neighbors can use only the other two colors, which
differ in two places. A step between them with correct lists
would cost $2s+2$. Hence this entire neighborhood has one
color.

The graph would now be bipartite. Separate the two pair colors
and put every singleton-colored vertex on the side opposite
its neighborhood. Yet after matching the two pools it contains
a copy of $KG(2p+1,p)$ since $q\ge2p+1$. In cyclic order on
these $2p+1$ indices take consecutive windows of length $p$,
advancing by $p$ each time. They form an odd cycle, a
contradiction.
