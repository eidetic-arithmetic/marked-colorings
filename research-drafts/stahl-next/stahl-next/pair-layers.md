# Counting forced members by their marked points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Consider the [minimal improvement problem](three-loss.md#theorem)
at loss at most 26, either with or without the smaller-trace
constraints. Let $w$ be the total mass. Remove the ordinary
Hilton–Milner centers and their colors, leaving $m$ points.
The following bounds apply to the **retained** order.

| $w$ | 0 | 1 | 2 |
|---|---|---|---|
| Maximum $m$ | 15 | 14 | 13 |

At $w=2,m=13$ some Hilton–Milner color at a mark is necessary.
The proof uses no catalog of large intersecting families beyond
the [retained pair bounds](retained-pairs.md#theorem).

For positive weights the [extended proof](Marked-Radius-Audit.md#retained-profiles-with-at-most-29-losses)
gives these conclusions at all original orders still possible, and
improves the marked row at $w=1$ to 13. The numerical allowances
below are for the indicated smaller initial ranges.

## Center counts

Start at the original $n$, where $12\le n\le17$ and $w\le2$,
with $n\le16$ if $w=2$. All families are maximal nonstars.
Every ordinary center of a Hilton–Milner family has just one such
family, with no loss through that point. At marks the numbers
of these families fit under the weights. These facts follow from
[charging losses at a center](center-loss.md#theorem).

Even at a double mark $x$ only one such color is possible. To see
this, no loss through $x$ can occur at a hole of that color, a
set through $x$ disjoint from its exception $E$. Replacing by a full
star would save at least one there at cost at most one on $E$. We
could then consume the star and a mark, preserving any smaller-trace
requirements as in the [three-unit proof](three-loss.md#theorem).
Two identical exceptions would exceed the bound $|P(E)|\le1$.
Two different ones meeting each other violate
$P(E-v+x)\subseteq P(E)$ by choosing $v$ leaving a common point.
For disjoint exceptions every $E-v+x$ is a hole of the other
family, yet has loss at least two.

Let $z$ count the marks and $j\le z$ the remaining Hilton–Milner
colors. Their exceptions lie in the retained ground by the
[neighbor test](three-loss.md#what-survives-deletion). Write $L=43-m$
if $w\le1$ and $L=42-m$ at $w=2$. Since each removal costs at most
one, the remaining $m-7+w$ classes have loss at most $L$. Use the
original transversal pairs within these $m$ points. Type $t=0$
means no pairs, $1$ through $4$ a star with that many leaves, and
$5$ a triangle. Precisely the $j$ classes above have type 4.

A star with at least three leaves has at most $n-4$ original members
outside its center, since these must contain all the leaves.
In all classes together each ordinary point can be the center of
at most one such star, and each unit mark of at most two. Indeed
two and three such roles respectively give fewer than 44 exceptions in all,
contrary to the [two-saving theorem](two-savings.md#what-this-gives-for-a-single-saving)
applied **before** restriction. Use no such test for a double mark
or the vertices of a triangle.

## How far can the pairs cover?

Let $V=\binom m4+w\binom{m-1}3$, and write $C_t$ for the capacity
at $m$, including $C_5=C_3$. Then all forced memberships together
can exceed demand by at most
$$
 b=L+\sum C_t - V .
$$
Indeed sum the actual restricted class sizes. Subtract their total
excess to get the demand paid. Every membership forced by a retained
pair is genuine.

Use $u=m-z$ ordinary points, and write $I$ for the number of
independent four-sets of the graph of pairs there. Let $F$ count
the ordinary four-sets forced by each class, summed with multiplicity.
They waste at least $(F+I-\binom u4)_+$ memberships. For a star with
$a$ ordinary edges the contribution to $F$ is
$\binom{u-1}3-\binom{u-1-a}3$. For an ordinary triangle it is $C_3(u)$.
A triangle meeting marks has one or zero ordinary edges.

For each marked point $x$ count forced memberships on sets $x+T$
where $T$ is an ordinary triple. A class with $g>0$ edges from $x$
to ordinary points contributes exactly $\binom u3-\binom{u-g}3$.
Any ordinary edge in that class meets the set of these $g$ neighbors.
With $g=0$ the count is $\binom{u-1}2-\binom{u-1-a}2$ for an
ordinary star, or $3(u-3)+1$ for an ordinary triangle. Charge the
positive part of the sum above $(1+e_x)\binom u3$.

If $x$ is a unit mark take the maximum of this charge and the
following one. For the successive neighbor sets of sizes $g_i$,
discard arbitrary occurrences to bring the sum down to $u$ if
necessary. The excess is at least
$$
 \sum_{i<j<k} g_i g_j g_k
$$
using the shortened sizes. To see this, move any repeated point
in one neighbor set to a globally unused point. On triples meeting
both or neither of the two points the count is unchanged. Pair
triples using exactly one by exchanging the two points. Whenever
a membership moves, it moves from the side initially having at
least one more, since no other neighbor set uses the new point.
This cannot increase the sum of excesses above two. In the end the
neighbor sets are disjoint and the displayed count is exact for
these crossing edges alone.

With two marks $x,y$, a pair $xy$ forces every $xy+P$ for ordinary
pairs $P$. Otherwise a class with a crossing edge forces all $P$
meeting the ordinary neighbors of the two marks together. If both
neighbor sets are nonempty without $xy$, they are identical
singletons at the center of a star. With no crossing, count just
its ordinary edges. Charge the total above $3\binom u2$, clipped at
zero.

These layers are disjoint. If the marked charges total $B$, require
$$
 B\le b,\qquad I\le\binom u4-F+b-B.
$$
For a first lower bound on $I$ use the
[partition and star bounds](../stahl-four/core.tex), splitting an
ordinary triangle into stars of sizes two and one. Both bounds
permit repeated edges.

## The unmarked stars at sixteen

When $w=0$ the first bounds suffice for $m=17$. At sixteen only the
four rows in the table below remain, omitting type zero. The leaves
of each of the three-edge stars are independent. Otherwise another
class contains every original member missing the center, so
replacement by a full star and deletion of that point are possible.

Here is a further lower bound for a union of $k$ such stars, with
distinct centers, up to three leaves each and independent leaves.
Write $v=m-k\ge6$. Let $s_i$ be their respective leaf counts outside
the centers. With $q$ distinct edges among centers,
$q\le 3k-\sum s_i$. Let $J$ be the sum of the $q$ largest numbers
$v-s_i-s_j$ for pairs of distinct centers. Adjacent centers have
disjoint outside leaf sets. Indeed a shared leaf and the other
center would be adjacent leaves of the star supplying the center
edge. Thus $J$ bounds the sum, over adjacent pairs, of their numbers
of common outside nonneighbors.

Let $A_r(h,t)$ be the sum of $\binom{a_i}r$ for $h$ integers
differing by at most one of sum $t_+$. Use zero if $h=0$. Convexity
gives a lower bound for any nonnegative parts with at least this
total. Set $d=kv-\sum s_i$ and $p=\binom k2-q$. Counting independent
four-sets with zero through four centers gives
$$
 I\ \ge\ \binom v4+\sum_i\binom{v-s_i}3
 + A_2(p,A_2(v,d)-J)
 + \big(A_3(v,d)-(k-2)J\big)_+
 + \left(\binom k4-q\binom{k-2}2\right)_+ .
$$
In fact the outside vertices have $d$ nonneighbors among centers
in total. For two centers first count pairs among those nonneighbors,
subtract at most $J$ for adjacent pairs, and balance the remaining
counts over the $p$ nonadjacent pairs before choosing two outside
vertices. For three centers subtract all triples using a center
edge, at most $k-2$ per common outside nonneighbor. With four
centers just use the union bound.

Minimize over the multisets of $s_i$ and all allowed $q$. The extra
single edge in the third row can destroy at most $\binom{14}2=91$
independent sets.

| Three-edge stars | Single edges | Upper bound on $I$ | Lower bound |
|---|---|---|---|
| 6 | 0 | 516 | 609 |
| 7 | 0 | 389 | 443 |
| 7 | 1 | 342 | 352 |
| 8 | 0 | 262 | 309 |

## The remaining marked graphs

[The layer count](pair_layers.py) enumerates multisets of class types.
For each type it takes multisets of the placements of the marks as
center, leaves, triangle vertices or unused. Each type-four center
is a distinct mark. Keep just the data entering the preceding tests,
including role counts. For one unit at $m\ge15$ only 50 rows remain,
all at fifteen. For two units at $m\ge14$ and at thirteen with
$j=0$, only 88 rows remain, all at fourteen with two marks and two
marked centers.

For each ordinary graph type list keep the largest upper bound on $I$
requested by any remaining row. This gives 21 tests on fourteen
ordinary points and 12 tests on twelve. In
[ordinary_pairs.cpp](ordinary_pairs.cpp) place all stars and triangles
successively. Start the independent count at $\binom u4-F$ and add
at each step the number of forced sites already forced by an earlier
group. The final count is exactly $I$ and the increments are
nonnegative. For symmetry, in each consecutive run of labels with
the same earlier roles, put the new center first, then leaves or
triangle vertices, then unused points. Give a single edge the
smaller endpoint as center. These permutations preserve all earlier
groups. No graph attains its required upper bound.

Run `leancap-run bash replay-layers.sh` in this directory, including
the retained-pair check.
