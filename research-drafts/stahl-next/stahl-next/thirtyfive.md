# Four intersecting exceptions and a split between centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 35 cannot be a first failure of the rank-five residue-four
formula. The [general price tests](five.md#single-demand-certificates)
leave thirteen profiles with support $z\ge5$. For $d=W-z=0,1,2,3$
the respective upper bounds on $z$ are $9,8,7,5$. We use the
[ordinary degree prices](thirtysix.md#result) together with two
new constraints. Every intersecting family of distinct exceptions
at ordinary Hilton–Milner centers has size at most four. Repetitions
with different centers restrict the other colors on the marks.
Repetitions at a common center force extra coverage on a unit layer.

Run `leancap-run python3 -B thirtyfive.py`. The
[80 rows](thirtyfive.txt) have minimum margin $198826824$ at
scale $10^6$. This occurs at six unit marks in case 3 below, with
68 through 71 ordinary edges.

## Four distinct intersecting exceptions

The following holds in a [minimum-mass first failure](heavy.md#theorem)
at any $n\ge15$. Use maximal intersecting classes. Call a point
ordinary if its weight is zero. At an ordinary center $x$ of a
Hilton–Milner class let $E$ be its unique exception. Write $P$
for the full palettes. Then $E$ is tight and
$$
                   P(E-v+x)\subseteq P(E) \qquad(v\in E).       \tag{1}
$$
For a slack exception delete the center and class. An extra name
on the left could take the exception on deleting $x$ by
[one-exception repair](repair.md#one-exception). Both operations
would give a saving at smaller order. In particular for ordinary
$v$ we have equality, and for a unit $v$ at most one name on the
right is missing on the left.

Consider two distinct meeting exceptions $E,F$ at ordinary
centers $x,y$ respectively. Their centers must differ. Otherwise
choose $v$ leaving a point of $F$ in $E-v$. The class with
exception $F$ serves $E-v+x$ and misses $E$, contrary to (1).
Also $y\notin E$. Otherwise the class at $y$ serves $E$, so by
equality in (1) it serves $E-y+x$. Thus $F=E-y+x$. Deleting both
centers with their classes loses nothing, again impossible.

**At most four distinct exceptions are pairwise intersecting.**
Indeed take five and let $X$ be their five centers. The five
classes all miss $X$, which requires one payment. A color paying
there has no member disjoint from $X$. Delete $X$, the five
classes and this additional color. On the remaining ground
restore the five distinct exceptions by **one** new intersecting
class. This leaves exactly the saving at $n-5$ with all the
same marks, a contradiction.

Choose just one primary color per distinct exception. For any
odd $j\le z$ and any $j$-subset of the marks the exceptions
containing a majority of this subset pairwise intersect. Thus
if $a_k$ primary exceptions have $k$ marks,
$$
 \sum_{k=0}^5 a_k\,M_j(z,k)\le4\binom zj,\qquad
 M_j(z,k)=\sum_{h>j/2}\binom kh\binom{z-k}{j-h}.              \tag{2}
$$
Only $j=1,3,5$ are used here.

## Copies of one exception

If a further class with exception $E$ has a different ordinary
center $y$, its name is absent from $P(E-v+x)$ for all $v$.
Hence $E$ consists entirely of marks. In the applications of this
observation $d\le1$, so it has a unit $v$. By (1) at most one
copy can be centered elsewhere, for **each** center used.
Consequently either all copies have the same center, or there
are exactly two, one at each of two centers. Call the latter a
split exception. A class with an entirely marked exception at
an ordinary center is called pure.

Keep all the ordinary transversal edges in the
[graph calculation](thirtysix.md#the-two-layers), with one
change. At each exception that is not entirely marked, enter
the ordinary edges of just the primary copy. All other copies
have the same center, so the simple graph is unchanged.
Omit the other copies' edges also from all counts of additional
waste and levies involving ordinary edges. Still charge for
their actual forced memberships and keep their crossing groups.
The proof of the degree inequality uses only the entered edges.

For each distinct pure exception designate a second copy if one
exists. Every copy from the third onward has the same center as
the first two. On each selected unit layer omit all its payments
and crossing groups. Every payment there is duplicated by the
first two copies, so coverage at demand two is preserved.
The class still has its exception, and on layers with at least
two marks keep its entire allowance. At the $d$ marks outside
the selected $z-d$ units it can pay at most $d\binom{m-1}3$
sites with just one mark, with $m=n-z$.

## Four-leaf classes with six marks

Suppose $z=6$, $d\le1$, and write $B$ for the marks. Let $t$ count
the distinct pure exceptions $E_i=B-i$ and $s$ the split ones.
They satisfy $s\le t\le4$ by the intersecting bound. If $t>0$
there is no marked Hilton–Milner center. Indeed such a center
$y$ must be a unit, with exception $E_y$ by
[repair](repair.md#one-exception). All $P(E_i)$ are then subsets
of $P(E_y)$, with equality at all units. A pure color serves
exactly one of these sites, which is impossible.

Consider a four-leaf class centered at a mark $y$. The center
must be a unit since a double would have no tie for
[one-trace repair](repair.md#exceptions-through-a-common-trace).
Let $k$ of the leaves be marked. If $E_i$ is split and this class
serves $E_i$ through $y$, it must serve both $E_i-y+x$ and
$E_i-y+x'$ for the two ordinary centers $x,x'$. In (1) the one
missing name is already used by the opposite copy. Consequently
**all four leaves must lie in $E_i-y$**.

* If $s\ge2$ then $k=2,3$ are impossible. Some split exception
  contains $y$ and necessarily a marked leaf, so it is served.
* If $s\ge3$ then $k=1$ is impossible as well, since some
  split exception contains both marked points. For $k=4$ two
  different split exceptions contain $y$. Their intersection
  off $y$ has only three points. Thus only $k=0$ is possible.
* Suppose $s=2$ and $t\ge3$. For $k=1$ the center and marked
  leaf must be the two omitted indices of the split exceptions.
  Take a third pure exception $E_l$ and an ordinary center $x$
  there. The class serves $E_l$ but misses $E_l-y+x$, which
  lacks the three ordinary leaves. By (1) at most one such
  class can have each center, so there are at most two.

## Identical singleton groups

At a selected unit mark, two copies with the same ordinary
center and the same pure exception through this mark supply
identical singleton groups. Designate the first two such copies.
For different exceptions their ordinary centers are distinct,
since the exceptions intersect on five or six marks.

Suppose $h$ pairs of identical singleton groups are prescribed
at distinct ordinary points. In the [unit-layer calculation](thirtysix.md#the-two-layers)
write $c_j$ for the group counts, $r=\sum j c_j\le m$, and
$f=m-r+h$. The minimum excess beyond two forced payments
from groups is
$$
 V_h=\sum_j c_j L_{m+1}(j)-2\binom m4+2\binom f4+
  \sum_j(c_j-2h\mathbf 1_{j=1})
        \left(\binom{f+j}4-\binom f4\right).                \tag{3}
$$
Indeed move every repeated occurrence other than the fixed
pairs to an unused point as in
[the balancing proof](laminar.md#the-other-unit-layers).
Whenever an overlap remains beyond the designated pairs,
some movable occurrence is available. At the minimum there
are $f$ unused points. Of the four-sets, $\binom f4$ meet no
group. A four-set meeting just one group takes at least one
point of that group and any others from the unused points.
The group cannot be in a designated pair. This proves (3)
by summing the service and correcting for the two shortages.

Use this test for $h>0$ and add the [ordinary edge waste](star-prices.md#saturated-sites-on-one-unit-layer)
$w(\ell-s_y)_+$, with $s_y$ ordinary edges in colors with a
group at this mark. We omit any further gain from the degrees
in this case. With a discount $A$ per designated pair and
levy $L$ the rebate is bounded by the maximum of
$$
 \sum_j c_jp_j+h A-Y_1(V_h+w\ell)
       +(Y_1w-L)_+\min(\ell,4c_1+c_2).
$$
Use $2h\le c_1$ and the case limit on $h$ below. With $h=0$
use the [full earlier rebate](thirtysix.md#combining-the-prices).
For $r>m$ use the original truncation at the first step over
$m$, allowing the **full case limit** times $A$ regardless of
how many pairs are present in the prefix. All omitted group
discounts are then paid by their forced memberships in the
excess estimate.

## The cases

Use case 0 for $d\ge2$ or $z\ge7$. It just uses the earlier
prices with no restrictions specific to ordinary exceptions.
At support five allow four leaves at marked centers when
$d=3$. When $d\le2$ the [earlier exclusion](thirtysix.md#individual-classes-and-count-discounts)
applies unchanged.

For $d=0,1$ and $z=5,6$ use the following table. $T$ bounds the
number of primary pure classes and also the number of second
copies. In the column $R$ count the second copies using the
split price. In cases 1 and 6 give **all** second copies that
price. In cases 3 and 5 price only the actual splits this way.
The remaining second copies in these two cases earn the
identical-group discount at least $5-d$ times each, with a
limit $H$ on the number at any selected mark.

| Case | Condition | $T$ | $R$ | $H$ | Marked centers with four leaves |
|---|---|---:|---:|---:|---|
| 1 | $z=5$ | 1 | 1 | 0 | Impossible |
| 2 | $z=6$, $t=0$ | 0 | 0 | 0 | Any |
| 3 | $z=6$, $t>0$, $s\le1$ | 4 | 1 | 4 | Any |
| 4 | $z=6$, $s=t=2$ | 2 | 2 | 0 | $k=0,1,4$ |
| 5 | $z=6$, $s=2<t$ | 4 | 2 | 2 | $k=0,1,4$, at most two with $k=1$ |
| 6 | $z=6$, $s\ge3$ | 4 | 4 | 0 | $k=0$ |

Cases 3 through 6 exclude all marked Hilton–Milner centers.
In case 2 omit pure classes. As before, at support five the
number of Hilton–Milner classes is at most $n-12$ by deletion
to eleven. Otherwise use $b-3$.

## Replay

Each [price row](thirtyfive.txt) gives $z,d$, case, lower
and upper edge bounds, six layer prices, then the ordinary
edge price, degree price, levy, Hilton–Milner discount,
lower and upper interval multipliers, and five group prices
in [the order-36 calculation](thirtysix.md#replay). All
are nonnegative. The last eight numbers give the following
further discounts, also subtracted from the required bill
at the indicated limits.

* Three prices for (2), at $j=1,3,5$. Discount the primary
  copies according to $M_j$ and allow $4\binom zj$ units.
* The primary pure, second and split prices at limits
  $T,T,R$ respectively.
* The price $A$ in the new rebate.
* In case 5 only, a price at limit two on four-leaf stars
  at a mark with just one marked leaf.

The [integer check](thirtyfive.py) tests the class bills
individually, then compares the required bill to $b$ times
their maximum. Counts and prices use the reduced multigraph
throughout. The intervals must cover all edge counts from
zero through $5b$ for each case.

As a regression test, `leancap-run python3 -B check_degree_prices.py`
compares (3) to direct enumeration at $4\le m\le8$ for every
permitted size list with at least one designated pair. Fixing the
designated points first gives 81,454 configurations.
