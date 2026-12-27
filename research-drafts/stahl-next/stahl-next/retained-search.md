# Testing several regular colors at once

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Scope

For the [six retained demands](retained-catalog.md#how-far-the-large-lists-have-to-reach)
on twelve or thirteen points, the regular colors must reach the
target $T$ with maximal intersecting families of diversity at
least two. With a marked Hilton–Milner class, every other
completion must have a member disjoint from its five-point
block. Thus none pays inside that block. Every eligible family
has initial gain equal to its size.

Here are the necessary tests in [retained_search.cpp](retained_search.cpp).
They apply to the completions on this ground. We allow pairs that
were absent before restriction and pairs repeated across completions.

## Placing a completion by its generators

Choose successively by largest gain on the support of current
positive demand, breaking ties first by earliest type in the
[large list](retained-catalog.md#generating-the-lists) and then
by largest gain away from the mark. Remaining ties are allowed.
If more than one representation is possible, fix one for each
class and carry it along under permutations of the ground. With
$k$ colors left and target $T$ still to pay, the next gain must
be at least $q=\lceil T/k\rceil$. Respect every prior maximum
on its earlier support. Sizes never exceed the first gain.

Use [the same transposition cells](eleven.md#placing-two-families)
as at eleven. The initial target cells distinguish the mark and
its exceptional set where applicable. Split these cells by
transpositions preserving each chosen family. On the source
side order points by cells as in [eleven_types.hpp](eleven_types.hpp).
Record every inclusion-minimal pair, triple or four-set whose
extensions all belong to the family. Check that the extensions
reproduce the family by equality of the full masks.

When all points of a generator have images, add **all** its
extensions to the current mask. For a class of size $s$, at
most $s-q$ sites of this mask may be outside positive demand.
Also use the [degree and two-point tests](one-eleven.md#bounds-during-placement).
Stop assigning points as soon as all generators are placed.
The remaining labels cannot change the mask. See
[retained_shapes.hpp](retained_shapes.hpp).

## Upper bounds on future gain

Write $R$ for the current support, $R^-$ for the support before
the last choice, $u$ for its gain and $s$ for the first gain.
For a regular maximal family let $H$ consist of the forced
extensions of its transversal pairs, possibly empty. Write $C_t$
for the [size cap](retained-pairs.md#theorem) with $t$ pairs and
$C_5=C_3$ for the triangle. Write $b_x$ for the number of sites
of $R$ through $x$. A ceiling on current gain is
$$
 p=\min\left(\min(s,C_t)-|H-R|,\quad u-|H\cap(R^--R)|\right).
$$
Indeed the full class contains $H$, and every forced member lost
from the last support counts toward its earlier gain. Ignore
groups forcing a forbidden site.

Put $g=m-8$. Apply the following refinements, using the [gaps for
maximal classes](independent-gain.md#allowances-and-charges) on
the full retained ground.

* With no pair, also bound the gain by
  $\max(C_0-g,\max_x b_x+3)$ since only Zhang's first family
  exceeds the smaller size.
* For one pair $xy$, either lower $C_1$ in the formula by $2g$
  or impose $\max(b_x,b_y)+2$. For two pairs at $x$, either
  lower $C_2$ by $g$ or impose $b_x+2$. Take the larger of the
  two resulting ceilings in each case. This uses exactly two
  exceptions in the large alternative.
* For three pairs in a star at $x$, the gain is at most
  $b_x+m-4$ by counting exceptions. There is no analogous
  center test on a triangle.

## Discounting overlap with a future class

Among the remaining classes take one with largest ceiling $a$,
having forced set $H_a$. Then $a\ge q$. Write $S$ for the sites
of current demand one. There must be a further class with ceiling
$b\le a$ and forced set $H_b$ such that
$$
 b-|H_b\cap H_a\cap S|\ \ge\
 \left\lceil\frac{T-a}{k-1}\right\rceil.
$$
After crediting the first class, every further class loses at
least its indicated forced overlap, even when several of them
were forced on the same site. We only ask for one class to attain
the average. Repeated groups are allowed.

[retained_prices.hpp](retained_prices.hpp) enumerates these groups.
Discard a group below $T-(k-1)u$ since no other class can exceed
$u$. If the no-pair bound reaches $q$, omit the test. Otherwise
some nonempty group must reach $q$. After this check, also omit
the overlap test if the largest available bound plus $(k-1)C_0$
reaches $T$. In the remaining case the second ceiling must exceed
$C_0$, so we only needed groups with ceiling at least
$$
 \max\{T-(k-1)u,\ \min(q,C_0+1)\}.
$$
For this threshold $l$, at most $s-l$ forced sites may miss
$R$. This holds even for a single edge in the group or for any
two of its edges. Two incident edges have $m-3$ common extensions.
A third star edge shares $2(m-3)-1$ sites with their union. These
counts allow testing partial groups by addition before forming
the unions. For triangles take the largest vertex as the common
endpoint of the first two edges.

## Deleting a point before placement

For one mark and no remaining Hilton–Milner color, the same
test at twelve excludes **loss 32**. This holds for any six
intersecting families of diversity at least two on twelve
points. The only change is the [target of 628](retained-catalog.md#how-far-the-large-lists-have-to-reach).
The two-color graph still has at most
$\lfloor 2\cdot628/6\rfloor+32=241$ vertices.

Consequently in the corresponding thirteen-point test at
budget 29, **every color has at least four exceptions off
each ordinary point**. Otherwise delete that point together
with the color. This leaves six colors with loss at most 32
on twelve points. Each can be [completed with diversity at
least two](nonstar-ten.md#restriction-while-preserving-diversity).
The contradiction applies directly to the maximal families
being placed at thirteen.

Check this exception count as each point is placed. In the
[price bounds](#upper-bounds-on-future-gain) only the marked
point can give the large size alternative with three exceptions
at $t=0$ or with two at $t=1,2$. For a three-leaf star at
an ordinary point $x$, four exceptions of the form $L+y$ with
$L$ the leaf triple rule out every member through $x$ missing
$L$. By maximality all extensions of $L$ are then required.
Add these to the forced set. Both this family and the triangle
have size $K_m$, so neither can occur when the first size is
smaller.

## The last two labels

Use one vertex for each outstanding unit. Copies of the same
site are adjacent, as are units on disjoint sites. First pack
disjoint odd cycles. One double site and one disjoint site give
a triangle, as do three mutually disjoint sites. The next test
finds five-cycles $i,x,j,k,y,i$ with $x,y$ distinct neighbors of
$i$ and $j,k$ adjacent second neighbors. Each cycle needs a
separate loss. The tests use cycles on disjoint vertex sets.
When a packing fails to exceed the budget, start again with the
entire graph.

Test [two-color deletion](eleven.md#finishing-with-two-unrestricted-colors)
on the graph. Each available color contributes at most one unit
at a site, so these assignments also allow partial payment of
doubles. All double sites contain the same marked point. Thus a
second copy only has neighbors in the first layer. The graph
size bound is checked at construction. Selecting down to two
leaves at most $\lfloor 2T_0/k_0\rfloor$ unpaid target units
plus the budget, with $T_0,k_0$ the starting target and count.

For a survivor branch again, keeping a pool of all four-sets
meeting every site assigned to a given label. As in the [return
to eleven](return-eleven.md#charging-unserved-triples-to-the-removed-colors),
the full completion lies in its pool. Require **at least two
members off every point** in each pool. Cap assignments to each
label by the preceding gain. Keep the deletion branch even for
an otherwise free singleton, since assigning it changes a pool.
One may interchange the two labels when no lists are prescribed
and both the pools and remaining caps coincide. See
[retained_tail.hpp](retained_tail.hpp).

## Regression tests

[retained_checks.cpp](retained_checks.cpp) compares generator
placement with full placement across a three-cell partition for
every type, first on the whole support and then on a thinned
support with a forbidden block. It also supplies permutations
of catalog entries as explicit witnesses to test the price bounds
and odd-cycle packings, and tests feasible zero-loss two-color
instances. These are separate from the exhaustive searches.

| Order | Placement comparisons | Matching outputs | Price tests above $k C_0$ out of 12000 | Feasible two-color tests |
|---|---:|---:|---:|---:|
| 12 | 554 | 261059 | 5521 | 120 |
| 13 | 1440 | 1003147 | 8117 | 120 |
| 13 with four exceptions off each ordinary point | 1440 | 981030 | 8249 | 120 |

## Replay

From this folder run `leancap-run bash replay-retained.sh`. The
first optional argument selects order 12 or 13. The second selects
`check` for regression tests, or a row given by its two bits
$w,j$ in order. For example `leancap-run bash replay-retained.sh 12 00`
tests the unmarked row at twelve. For `10` at thirteen run `10`
at twelve as well. A third argument `direct` selects the
original budget 29 without using any smaller-ground bound.
Assertions must be enabled.
The progress lines count prefixes after successive selections.
At the last depth the two packing counts, the last price cut
and the number of graphs sum to the prefix count.

The following rows exclude a total loss of at most 29 on the
retained ground under the conditions in the [scope](#scope).
In each row no survivor passed the pool test.

| Order | $w,j$ | Total loss tested | Prefix counts | Graphs | Unrestricted survivors | Two-color nodes | Pool nodes |
|---|---|---:|---|---:|---:|---:|---:|
| 12 | 0,0 | 29 | 27 / 140607 / 26383186 | 1803692 | 6 | 302736598 | 62630090 |
| 12 | 1,0 direct | 29 | 18 / 14363 / 13308445 / 19101087 | 2 | 0 | 1280 | 0 |
| 12 | 1,0 | 32 | 18 / 18965 / 23455419 / 107515597 | 271 | 0 | 174433 | 0 |
| 12 | 1,1 | 29 | 522 / 744285 / 17763331 | 141 | 0 | 35399 | 0 |
| 13 | 0,0 | 29 | 27 / 90441 / 107076119 / 445815240 | 1194 | 0 | 149894 | 0 |
| 13 | 1,0 | 29 | 8 / 1181 / 87764 / 1383505 / 939 | 0 | 0 | 0 | 0 |
| 13 | 1,1 | 29 | 439 / 480184 / 140901942 / 98251 | 0 | 0 | 0 | 0 |

This completes the six exclusions used in the
[unrestricted distance theorem](distance.md#lower-bound).
At thirteen with no mark the two successful packing counts were
445125912 and 688134. The final price cut removed no further
prefixes, leaving exactly 1194 graphs to test.
