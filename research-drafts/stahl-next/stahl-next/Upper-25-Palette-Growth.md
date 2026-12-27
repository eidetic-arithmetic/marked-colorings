# Ordinary palette growth with four disjoint projections

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $14\le m\le18$ ordinary points and three additional points.
There are at most four rows of size four. Their ordinary parts
are pairwise disjoint and have size at least two. Properly label
all ordinary five-sets not containing an entire row. For an
ordinary set $E$, let $P(E)$ denote the labels used on these
sites avoiding $E$. If at every ordinary pair
$$
             |P(E)|\le m-7+h(E),
$$
where $h(E)$ is the number of rows contained in $E$ and the
three additional points together, then
$$
        |P(\varnothing)|\le m-5,
        \qquad |P(\{x\})|\le m-6\quad\text{for every }x.
$$

## Core degree test

On $13\le n\le18$ ordinary points, consider a proper coloring
of the five-sets avoiding $r\le4$ disjoint quadruples. If $N$ labels
occur, write $N=n+d-6$. The core of a label is the intersection
of all sites carrying it, of size at most five. Assume the sum
of core incidences is at least $dn-\epsilon$, where $\epsilon\le1$
for $r\le3$, or $\epsilon\le n-16$ for $r=4$. We prove $d\le1$.

Suppose $d\ge2$. The inequality $dn-\epsilon\le5N$ gives
$d\le4$. Let $z,s$ count empty and singleton cores and let $T$
list the other sizes. By Hilton–Milner for the empty cores and
Erdős–Ko–Rado for the singleton cores we require
$$
\begin{aligned}
 z+s+|T|&=N,\\
 s+\sum_{t\in T}t&\ge dn-\epsilon,\\
 zH_n+s\binom{n-1}4+\sum_{t\in T}\binom{n-t}{5-t}
        &\ge\binom n5-r(n-4).
\end{aligned}
$$
The last inequality uses that each forbidden quadruple omits at
most $n-4$ five-sets.

There are two further tests in [the checker](upper25_palette_growth.py).
If the [forest schedule](five.md#a-general-cycle-lemma) can hit the
$r$ quadruples and $d+3$ of the largest cores, Schrijver contradicts
the remaining palette of at most $n-9$ labels. More generally choose
one edge from each of $h$ cores and each forbidden quadruple. In
this simple graph delete vertices of degree at least three and then
one point per remaining cycle. At most $\lfloor(h+r)/3\rfloor$
deletions suffice, charging disjoint sets of at least three edges.
All $h$ colors still vanish on stable sites of a cycle on the
remaining points. This excludes a profile whenever the order left
is at least ten and $h-\lfloor(h+r)/3\rfloor\ge d+3$.

Run `leancap-run python3 -B upper25_palette_growth.py`.
At $n=13$ the only remaining choice has $d=2$, five singleton
colors and four colors each on one site. On eight points avoiding
all singleton centers these four sites cannot cover the required
sites. Even three ordinary rows omit at most twelve sites on
eight points. For $n\ge14$, nothing survives when $r\le3$. When
$r=4$, every remaining instance has $d=2$ and at least seven
colors with cores of size at least two.

## Adding four disjoint quadruples to a forest

Any linear forest with at most five edges extends to hit all the
ordinary quadruples by internal edges. Process them one by one.
For an unhit quadruple the sum of degrees before any quadruple
edges were added is at most five because it was independent in
the original forest. If at most one vertex is saturated, there
are at least three available endpoints, and a path component
has at most two. If there are two saturated vertices, at least
one of the other vertices was isolated and is still isolated,
since the quadruples are disjoint. In both cases add an edge
between available vertices of distinct components.

Choose one internal edge in each of at least seven color cores.
Count repetitions when counting suppressed colors. If no vertex
is met by three chosen edges with repetitions, the graph has
maximum degree two. Repeated edges are isolated from other edges.
Breaking the simple cycles loses at most one color per three,
so at least five colors can be suppressed by a forest of at most
five edges. Add the quadruple edges as above.

Otherwise delete a point meeting $h\ge3$ chosen edges, erasing
those colors. If $h\ge6$ nothing else is needed. If $h=4,5$,
suppress two or one further colors by a forest. If $h=3$, at
least four chosen edges remain. Any three of them giving a
linear forest, with repetitions allowed, suffice. In the absence
of such a choice the edges are distinct and pairwise intersecting,
since two disjoint edges admit any third. At least four such
edges form a star. Delete its center, erasing at least four
further colors. In every case add the surviving quadruples to
the forest and complete it to a cycle. The number of colors
suppressed minus the number of deleted points is at least five,
which contradicts Schrijver for $N=n-4$. This proves the core
degree test.

## Applying the test twice

Fix $x$ and restrict the labeling off $x$, taking $n=m-1$.
If $N=|P(\{x\})|=n+d-6$ with $d\ge2$, then each other point
belongs to at least $d-h(\{x,y\})$ cores of this restriction.
Only size-two ordinary projections contribute to the allowances,
and by disjointness the sum incident to $x$ is at most one.
There are at most three surviving ordinary quadruples unless
all four rows were ordinary and $x$ avoided them all. In that
case there are no nonzero pair allowances. The core degree test
contradicts $d\ge2$ in each case.

On all ordinary points the resulting singleton bounds give core
degree at least $d$ at each point if $|P(\varnothing)|=m+d-6$.
Apply the core degree test again, now with zero slack. This
proves both claims.
