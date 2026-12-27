# Two surplus centers at fourteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [first rank-five failure](five.md#theorems) at order 14 the
largest residual weight is **at most three**. Thus a sufficient
test there is
$$
                  \chi_{16}(KG(14,5))=48 .
$$
We prove a local fact for arbitrary weights first. A **large**
class on fourteen points is a maximal intersecting five-family of
size above 550, the size of a triangle. Choose any point of
maximum degree as its center. Its members missing that point
are its exceptions. The statements about nonstars below also
allow full stars with zero exceptions.

## Four large classes on one matching

On **any** remaining twelve points, some perfect matching retains
at most five exceptions of any four such classes together, counted
with multiplicity. A site is retained when it takes at most one
point from each pair. Count only exceptions on the twelve points.

Indeed the [large-class calculation](link.md#keeping-the-number-of-exceptions-in-the-price-table)
applies at fourteen. There are at most ten exceptions per class.
Four or more share a triple. With five or more, all but at most
one share a quadruple. To see this last claim, remove the common
triple to get a graph on ten points. If there is no common fourth
point the graph has a two-point cover, by the
[tail graph test](heavy.md#two-four-sets-suffice-above-triangle-size)
at ten. The three-edge alternative there cannot occur. Write
$a\ge b$ for the numbers of neighbors of the two covering vertices
outside the pair, $v$ for the size of the union of those neighborhoods
and $e$ for the indicator of the pair. Then $g=a+b+e$ is in
$[5,10]$. The count of four-sets meeting the graph is
$$
 P=28+\binom{8-a}{3-a}+\binom{8-b}{3-b}
       +(1-e)\binom{8-v}{4-v},
$$
with negative lower indices giving zero. This counts the possible
members through the center avoiding the triple. For $b\ge2$ we
have $P+g\le45$ by the small loop in [large](fourteen_centers.py).
That gives size at most $715-210+45=550$. Hence $b\le1$ as needed.

For up to three lists of at least four surviving exceptions,
prescribe one internal matching edge in each common triple. If
two triples share a pair, use that pair and hit the third by
it or by a disjoint edge. Otherwise each $s$ triples have union
of size at least $3s-\binom s2\ge2s$, so Hall's theorem suffices.
Complete the prescribed edges uniformly. With $i=0,1,2,3$ edges
prescribed, the retention probability of an individual site is
at most
$$
 \frac{2^{5-i}\binom{6-i}{5-i}}{\binom{12-2i}{5-i}}
       =\frac8{33},\quad\frac8{21},\quad\frac47,\quad\frac45,
$$
respectively. This is largest when the site takes one point
from each prescribed edge.

If we hit zero, one or two long lists and all remaining lists are
short, the expectations are at most $12\cdot8/33$, $9\cdot8/21$
or $6\cdot4/7$. If we hit three long lists, a remaining list of
at most seven sites gives expectation at most $7\cdot4/5<6$.
For a longer list use its quadruple. In **every** matching a
quadruple has at most four retained extensions, by taking any
point from the two unused pairs. Even with one exception to this
rule at most five are retained. This proves the claim.

## A limit on centers among ordinary points and unit marks

Consider a cover with $5+W$ colors against $1+e(S)$ and any group
$Y$ of at least two points of weight at most one. **At most
$e(Y)+1$ large classes can be centered in $Y$.** Otherwise subtract
each point's weight from its center count. The two largest signed
counts sum to at least two. Indeed if the second is negative,
discarding all later terms can only help. Otherwise use integrality.

Delete the corresponding two points $a,b$ and $2+e_a+e_b\le4$
large classes centered there. The remaining palette on twelve
points is one name short, and every loss is accounted for by a
deleted exception. Apply the preceding claim and
[six losses on every matching](six-losses.md#theorem).

The same argument applies on a group with arbitrary weights if
the two chosen centers together have enough classes and we can
hide their selected exceptions. In particular, all Hilton–Milner
classes on a group of at least two points together number at most
the weight there plus one when every two weights sum to at most
22. Otherwise delete at most 24 such classes, contradicting
the whole-ground bound of 25 on twelve points.

## The weight-four calculation

Use the [first-failure normalization](heavy.md#theorem) with least
total mass after fixing the order and largest allowed weight.
By the [earlier bounds](five.md#theorems) it remains to exclude
$e_x=4$ with all other weights at most four. Take maximal classes.
There are no stars. Write $q=W-4$ in this calculation only.
By the [four-support theorem](four-marks.md#theorem) and
[total mass bound](heavy.md#theorem), $4\le q\le12$.

Count $j$ classes of size at most 550, $u$ Hilton–Milner classes,
$p$ other large classes centered at $x$ and $r$ other large classes
centered elsewhere. Their sum is $9+q$. No Hilton–Milner class
has center $x$, since [ordered repair](repair.md#one-exception)
would require six weights of at least four. Thus $u\le q+1$.
For $q=4$ only five points are marked so every Hilton–Milner
center is ordinary and $u\le1$.

The [exception and size table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
gives these undominated upper bounds $(g,|F|)$, excluding
Hilton–Milner.

| Scope | Allowances |
|---|---|
| Any center | $(2,612),(9,598),(10,564)$ |
| Center $x$, $q<7$ | $(2,592),(3,578),(10,564)$ |

In the second row no other mark can tie four since at least
four other points are marked. A common quadruple of exceptions
would [allow repair](repair.md#exceptions-through-a-common-trace).
Let $X$ be the largest size in the applicable row for $x$.

Add the allowances for the $p+r$ classes, keeping coordinatewise
maxima. Require their total size to reach
$$
               2002+715W-550j-646u .
$$
If possible let $E$ be the greatest total exception count under
this requirement, plus $u$. On the link at $x$ require
$$
            5\cdot715+220q \le 550j+pX+220(u+r)+E.
$$
Each large class centered elsewhere can supply at most 220 sets
through both its center and $x$, plus its exceptions.

Replace all large classes by stars. For $j=0,1,2,3,4$ require
respectively $E\ge126,126,70,42,15$. Indeed, for $E<126$ the
[sorted-center reduction](large-thirteen.md#at-least-five-classes-of-size-at-most-405)
leaves $j$ colors on $11\le m\le9+j$ points with residual mass
$9+j-m$ and at most $E$ losses. Eleven points require 70.
Twelve require [42 without marks](hexagon.md#theorem) or
[at least 25 in general](six-losses.md#theorem). At thirteen
there are no marks. Four colors need at least 15 losses by
averaging a Schrijver cycle, since $14\cdot91<1287$.

The [integer calculation](fourteen_centers.py) leaves the
following counts of $(p,r,u)$.

| $q$ | $j=3$ | $j=4$ | $j=5$ |
|---|---:|---:|---:|
| 4 | 0 | 1 | 0 |
| 5 | 3 | 5 | 2 |

Every row has $u+r\ge q+2$. At $q=4$ all marks off $x$ are units.
At $q=5$ every row has $u\ge2$, so some Hilton–Milner center
is marked and there must be at least six marks. Again all marks
off $x$ are units. Apply the limit on centers with $Y$ the
thirteen points off $x$. This contradicts every row.

Run `python3 -B fourteen_centers.py` for the table and
`leancap-run bash replay-six-losses.sh` and
`leancap-run python3 -B hexagon.py` for the two matching bounds.
