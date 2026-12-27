# One additional loss on the seven-by-five split

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Let $U,T$ have sizes seven and five with nonnegative integral
marks of total weight $W$ on $U$ alone. On the $(3,2)$ layer
the minimum loss of $W+2$ colors against $1+e(S)$ is
[90](Odd-Split.md#a-sharp-loss-on-a-single-layer).

**Theorem.** At loss 91 the restriction is a copy of a
[seven-point optimum](Odd-Split.md#equality-on-seven-points)
with just one membership removed. Even after adding one arbitrary
intersecting color, the total loss on the $(3,2)$ and $(2,3)$
layers is at least 90.

Together with the [case of 90](Odd-Split.md#allowing-an-arbitrary-extra-color)
this forces each color in a strict improvement on 90 to occur at
least three times on every such $(3,2)$ layer. See also the
[other split](Layer-Defect.md).

## Every triple can choose among three partners

Think of triples $A$ on $U$ as rows and pairs on $T$ as edges
of a complete graph on five points. Write $d_A(P)$ for the loss
at $A+P$ and call the set of colors there its palette.

Fix a row $A$. Use the [one-step reduction](Odd-Split.md#a-random-embedding)
to the five points remaining after deleting two points outside $A$,
making the other two points outside $A$ first and second in order.
All neighbors of $A$ then map to the pair of first and second
points. Indeed a neighbor uses either one or both deleted points.
Thus the image of $A$ can be any edge of the triangle on the
last three points, with all other images fixed.

Relabel the five target points onto $T$ uniformly. This gives
three pullbacks, each with loss at least nine. Write $J$ for
the resulting triangle of possible partners and
$m_J=\min_{P\in J}d_A(P)$. The sum of their three excesses
over nine is at least
$$
        \sum_{P\in J}(d_A(P)-m_J).
$$
There is an additional cost of at least three if two edges
attaining the minimum have different palettes. Indeed their two
pullbacks cannot both be optimal, as each color size in an
optimum is 13 or 15 and a switch can change it by at most one.
Thus each minimum pullback already loses at least ten.

Each pullback has expected loss $91/10$ and $J$ is uniform over
ten triangles. Summing the displayed costs and the additional
charges over the ten triangles therefore gives at most **three**.

## Counting triangles

A graph of $h$ edges on five points has at most the following
numbers of triangles, by Kruskal–Katona or direct count.

| $h$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|---|---|---|
| triangles | 0 | 0 | 0 | 1 | 1 | 2 | 4 | 4 | 5 | 7 | 10 |

For each integer threshold strictly above the row minimum and
at most the row maximum, mark the $h$ edges reaching the threshold.
Its contribution to the displayed costs summed over triangles is
$3(h-t)$, where $t$ is the number of all-marked triangles.
Indeed each marked edge belongs to three triangles, and a
triangle reaching the threshold on every edge subtracts three.
The table gives $h-t\ge1$ for $1\le h<10$, with equality only
at $h=1$.

Thus each nonconstant loss row has one exceptional edge with
one additional loss. No additional charges are possible.
Its other nine palettes are all the same, since incident edges
among the nine share a triangle and both attain the minimum.
For a constant loss row, a nonconstant palette would make at
least three triangles have different palettes among minimizers.
Indeed split the edges by one varying color and use the table
on the two parts to get at most seven monochromatic triangles.
Even two such charges exceed the budget.

## Recovering the coloring

The common palettes on at least nine edges in each row define
intersecting colors on $U$. If a color occurred in two disjoint
rows, a partner in the first has three disjoint partners of
which at least two occur in the second. Hence the sum of the
row minima is at least nine. The total loss 91 forces equality
and a single exceptional edge in a single row. At that position
no new color can occur, by maximality of the colors on $U$ and
the same disjoint-partner argument. Since the common palettes
never exceed their demands, precisely one membership was removed.

Finally apply the [two-layer matching](Odd-Split.md#allowing-an-arbitrary-extra-color)
to the copied optimum. Every blocked pair uses one point of
each defining triple. For a majority there are three disjoint
witnesses taking the other two majority points. For a centered
color take the center, one unused leaf and any of the other
three available points. For a weight star outside the pair there
are six disjoint witnesses. Thus removing one membership never
eliminates all witnesses for a matched obstruction. Every repair
of an original miss still costs one distinct loss on the second
layer, proving the theorem.
