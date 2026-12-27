# Counting the same triangles at order 26

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Statement and notation

**Order 26 cannot be the first failure of rank-five residue four.**
Use a minimum-order, minimum-mass first failure of the
[marked problem](five.md#theorems), with maximal intersecting
classes. Use the [preferred saving](ordinary-paths.md#a-choice-at-six-marks)
at six marks. By the [weight reduction](one-double.md#theorem) and
[the exclusion at five marks](Rainbow-Joint.md#all-five-mark-first-failures-at-26), we need
$z=6,\ldots,10$ unit marks and $z=6,7,8$ marks with one double.
Thus with $d$ doubles there are $y=z-d$ units, $m=26-z$ ordinary
points and $b=17+z+d$ colors. Each five-set needs one plus its weight.

We use [the order-27 price argument](Upper-Layers.md) with four
changes. The first concerns what happens to the deleted colors on
the complementary ground. The second charges for ordinary triangles
appearing in many restrictions. The third tracks the bonuses of
colors losing edges on restriction. The fourth prices the unit
layers separately in the presence of a double.

Keep the [class notation](Upper-Layers.md#result-and-hypotheses).
The ordinary transversal graph $G$ is simple. Use the joint intervals
$$
 a\le E\le b',\quad X_-\le X\le X_+,\quad B_-\le B\le B_+,
 \qquad L\le T\le H
$$
for the number of edges, degree excess at four, degree deficit at two,
and number of triangles of this **one graph**. All incidence counts
use the original maximal classes. A forced site contains a transversal
pair of its class.

## Opposite grounds and triangular classes

Here is the deletion comparison in [upper26_deletion.py](upper26_deletion.py).
The eight-list reduction works for any minimum-order first failure
with $n\ge22$ and at most ten marks. We use the additional hard-class
bound only at $n=26$. Use a collection of assignments as in
[the six-type test](deletion-prices.md#theorem), with total weight of
distinct centers at most $K$. Use the letters $h,c,d',q,t,p$ there.
For the full collection $K=W$, the total weight. In this collection
allow the fourth role $q$ to mean either at most four arbitrary exceptions
or all exceptions through a fixed four-set apart from at most one
outlier. In the raw tests on ten and eleven points give this role
price $m'-3$ on $m'$ points. In other collections keep its meaning
of just the extensions of one four-set, costing $m'-4$.

### At most eight lists

Consider any selection of $s+K$ assignments with $s=n-12$. Reserve
up to the weight at each center, as many assignments as possible there.
Choose $s$ unreserved assignments, delete their centers and pad with
ordinary points to an $s$-set $D$. There are enough ordinary points
since at most ten points carry weight. Remove these $s$ names and
all reservations at the deleted centers. If the deleted and remaining
weights are $l,w$, respectively, this removes exactly $s+l$ classes,
leaving $3+w$ names on the complementary twelve points $Y$.
The possible losses are exceptions of the removed names.

Suppose $p'$ removed names have members in $Y$ and $j$ retained
names have none there. At most $s+l-p'+j$ names can serve $D$
since no color serves both grounds. By minimal order at least
$s-8+l$ names are required on $D$, as $s\ge10$. Thus $p'\le8+j$.
Use up to $j$ empty names to restore the lists of as many removed
colors on $Y$. This leaves **at most eight lists** to test, with
arbitrary residual marks. The argument allows lists much longer
than those of the [eight-list theorem](Opposite-Eight.md#theorem).

For the fixed trace roles use [the mixed matching table](mixed-lists.md#theorem).
Every sublist of at most eight classes must be tested when using
the preceding reduction. For $i$ pairs, $j$ triples and $k$ four-sets
use the indicated cap on individual entries. The $r$ most expensive
short lists cost
$$
       r+\min(r,c+d')+\min(r,d').
$$
Here the counts are those selected, and $r$ is at most $h+c+d'$.
With the original fourth role take $r$ as large as possible with
$r+i+j+k\le8$. In the full collection with $q$ selected fourth
roles, try each $0\le k\le q$, add $4q-3k$ individual entries
and use $r+i+j+q\le8$. An omitted fourth role can be charged
four entries even if replaced by a shorter list, so this covers
every sublist. The number of pair and triple roles may also decrease.
If every such test passes, a matching leaves at most nine losses,
contrary to the [ten-loss theorem](ten-losses.md#theorem).

### Flexible choice of a center

In the full collection let $p_\triangle$ of the pair roles be
triangular classes. In a second comparison take up to three classes
among $t+p_\triangle$. To each associate the trace triple or the
three vertices of its triangle. A matching can hit all these triples.
If two share a pair use that pair, then cover the third by it or
by an edge disjoint from it. If all intersections have size at most
one, the union of any three has at least six points. Hall's theorem
gives two distinct representatives per triple, distinct also between
triples.

For a triangle designate the vertex off the matching edge as center.
All exceptions contain the edge. This choice precedes the deletion.
A prescribed edge meeting the deleted ground leaves no exceptions.
The other prescribed edges are disjoint after suppressing repetitions.

For zero or one edge use the first two rows of the mixed table.
For two prescribed edges the individual caps with zero, one or two
four-set lists are $17,11,5$. For three edges they are $12,7,2$.
Indeed complete the edges by a uniform matching. With two edges
the retention probabilities of a five-set and four-set are at most
$4/7,6/7$, respectively. At least three or two points, respectively,
have to avoid internal edges among the eight free points. With three
edges the probabilities are at most $4/5,1$ by the same argument on
six free points. A retained four-set has four retained extensions.
In each case the expected total is less than ten. The test includes
all smaller numbers of prescribed edges.

### Combining the counts

The first four counts of the full collection sum to at most $b-4$
by [the opposite-ground theorem](Opposite-Eight.md#theorem).
For each count tuple try the indicated numbers of trace roles on
twelve points and fill the selection with the cheapest short lists.
The resulting tests give upper bounds on $t$, on $t$ if $p\ge1$,
and additionally on $t+p_\triangle$ in the full collection.
Impose the raw tests on ten and eleven as well. For fixed earlier
counts keep the largest $p$ and $p_\triangle$ allowed since their
prices are nonnegative. The endpoint compression of
[the six-type test](deletion-prices.md#the-maximum-discount) is
unchanged.

Use the [ordinary and additional collections](ORDER28.md#which-centers-can-be-deleted-together)
at $n=26$ as follows.

* Always use the ordinary collection with $K=0$ and the full one.
  The former includes ordinary-centered stars except a lone crossing
  pair and includes triangles with an ordinary vertex. It omits
  no-pair classes and lone pairs with at least three exceptions
  on both sides. At a lone ordinary pair both possible centers
  are ordinary. In both collections cap $h$ by the lesser of the
  applicable total HM bound and $n-13+K$.
* At six marks add to the ordinary collection all marked stars with
  at least four leaves. Use $K=2$ also with a double.
  By [the simultaneous tests](twentynine.md#three-simultaneous-deletion-tests)
  this follows from [unit columns](unit-columns.md#six-marks)
  and the preferred choice in the absence of a marked HM class.
  Otherwise use [moving the center](moving-hm.md#theorem).
  Take also the two tests adding only one of
  those possible centers, $K=1$, and sum them. When a pure site
  repeats at six units, one marked center suffices for the whole
  addition, as proved below. Use $K=1$ throughout that addition
  and count both single-center tests with the same center.
* At seven units with no marked HM center add $M_{40}$ alone with
  $K=3$. With a marked HM center add all marked stars with at least
  four leaves and use $K=4$ by the
  [one-center](seven-three.md#result) and [two-center](seven-centers.md#result)
  theorems. These results apply already at $n\ge16$.

### Paying for large classes

Use [the earlier roles](check28.py) with the exception count
measured at the cheaper endpoint in the lone-pair case.
The initial caps are [the rank-five caps](five.py), with the
[one-pair](cross-four.md) and [two- and three-leaf](cross-mixed.md)
improvements and the four-leaf cap of $n-5$ when there are
at least three exceptions. A class with four leaves is always
eligible for the fourth role. For an entirely ordinary trace of
a marked four-leaf class use the three-exception cap if any
ordinary member occurs. There must be at least two marked
extensions by [ordered repair](repair.md#exceptions-through-a-common-trace).
All allowances refer to **unforced** payments.

Here are the additional choices.

1. A no-pair class has three possibilities by
   [the short-list test](Upper-Triples.md#two-size-tests).
   Charge 3814 for three exceptions at some point, 3664 for
   the fourth role, or 3320 without any assignment.
2. At a lone pair, when the shorter list has three members
   use the three-exception bound and the third role on the
   full collection. With at least four on each side use
   [2198](Upper-Triples.md#four-members-on-each-side) and
   the fourth role if available, otherwise
   [1961](Upper-Hard.md#theorem) and no assignment.
3. With two or three leaves and at least four exceptions, use
   the fourth role if available on the full collection, independently
   of the actual center used in every other collection. Otherwise
   use the pair or triple trace throughout. In this last case the
   three-leaf allowance is at most [231](Upper-Wedges.md#application-to-three-leaves).
4. Triangles use the pair role and count also towards the flexible
   comparison. There are no unforced payments.

The price **small** counts the alternatives without one of the first
four roles, including all triangles. A truly hard class is always
among these, and at least four such alternatives are necessary.

For a further ordinary count choose the displayed test parameters
$r,a'$ in the checker. Each class can either cover all its ordinary
members by designated ordinary points costing $a'$ each, or pay
for one center and an upper bound on its remaining members on any
ground of size at most $r$. For a marked center with an ordinary
leaf one leaf covers all ordinary members. An ordinary center with
a marked leaf covers all of them itself. Use a transversal pair
inside the ordinary ground at cost $2a'$ whenever available, or
bound exceptions through $t$ ordinary leaves by $\binom{r-t}{5-t}$
and any smaller known list length. A no-pair class needs at most
five points, taking one ordinary member if any. Its first two
alternatives above also allow a center plus three or six exceptions
by the short-list test. These are [the costs in the code](upper26_prices.py).
Removing all designated points leaves some $i$ points. If $i\ge r$
look at $r$ of them, otherwise use all $i$. Thus the total cost
is at least
$$
       \min\left\{\binom r5,\min_{0\le i\le r}
                      \left(a'(m-i)+\binom i5\right)\right\}.
$$

## The triangle count shared by all restrictions

In the ordinary graph use [the nonneighbor recursion](thirtyfour.md#a-recursion-on-nonneighbors).
The independent five-set count is bounded below by the sum of
the weighted local degree bounds minus $\alpha T$, where
$$
 \alpha=\frac15\sum_{u,v}(3u+(m-3)v)w_{uv}
$$
and $w$ is the same convex combination at every vertex.
The old triangle price covers $\alpha T$. We add lower and upper
prices $l,h\ge0$ for the interval on $T$. Add $lL-hH$ to the
required amount and use a nonnegative triangle price at least
$\alpha+l-h$. Indeed $(l-h)T\ge lL-hH$.

Use the [closing prices](ordinary-paths.md#triangles-by-number-of-marked-leaves)
with the [new star costs](Upper-Wedges.md#ordinary-triangles).
A Hilton–Milner wedge with one marked leaf in its exception
uses the limit of three closures if all marks are units, six
with a double. An ordinary-centered star closing wedges of $j$
different HM exceptions pays $j$ times its edge count at the
largest possible closing price. That price can be chosen by
taking the largest of the corresponding linear bills. For
a triangular closer keep the old bound of four per edge. The
price of the star's own wedges can be dropped at an $O_{30}$
with $j>0$ and no double. Use the original star packing inequality
[at each vertex](Upper-Layers.md#result-and-hypotheses), now packing
$e+j$ incidences for these non-HM stars with $e\ge2$. The unused
degree excess on its left only decreases. Use the caps in
[the wedge proof](Upper-Wedges.md#ordinary-triangles), including
the possibility of no through-center member avoiding the leaves.

Two elementary consequences of the upper bound $T\le H$ are used
throughout [upper26_layers.py](upper26_layers.py). Write $P(s,a)$
for the smallest sum of $\binom{d_i}2$ over $s$ nonnegative
integers summing to $a$. Balance the integers to obtain it.
In any subgraph on $s$ vertices with $g$ edges, the number
of triangles is at least
$$
 t(s,g)=\max\{0,\lceil(2P(s,2g)-(s-2)g)/3\rceil\}
$$
by [common neighbors on edges](pair-overlap.md#repeated-hits-and-triangles).
This is nondecreasing in $g$ by convexity before rounding, since
the numerator starts at zero and we discard negative values.
Only $g$ with $t(s,g)\le H$ are possible. As lower bound on
independent triples with at most $e$ edges, use zero for $s<3$.
Otherwise use
$$
 I_H(s,e)=\max\left\{I(s,g_*),\,
  \min_{0\le g\le g_*}\left[\binom s3-(s-2)g+P(s,2g)-H\right]\right\},
$$
where $g_*$ is the largest feasible count under these two numerical
constraints and $g\le\binom s2$, and $I$ is the old
[cloning bound](paired-marks.md#counting-the-shortfall).
The inner expression is the degree identity for independent triples.
No regularity of the subgraph is assumed.

## Unit layers and bonuses

Apply [the one-mark count](Upper-Layers.md#a-mark-and-its-groups)
at the $y$ units. As there, write $c_i$ for group counts, $s$ for
removed edges, $e=E-s$, $u$ for the number of unhit points, $v$
for the number hit once, $g$ for remaining edges inside the unhit
set $U$, and $x$ for exposed endpoints outside $U$. Use both
[degree bounds](Upper-Layers.md#counting-exposed-endpoints) on $x$.
A color without a group and having $j$ ordinary edges gets a
fixed bonus $\gamma D(j)$ in the waste lower bound, where
$D(j)=2j-\nu(j)$ and $\nu(j)$ is $\binom j2$ for a star,
two for a full triangle. A triangle with one edge counts as a star.
The bonus is deducted from its class bill on each such layer.
Use integers $0\le\gamma\le20$.

### The cost of exposed endpoints

When bounding the saturated payments of an edge color, also count
$$
                      \gamma(\nu(j)-\nu(k))
$$
if $k$ edges survive in $U$. This extra amount is available even
though the full fixed bonus has already been counted. To see it,
write $J$ for the sum of the surviving $\nu(k)$, and put
$R=g(u-2)_+-\binom u3+I_H(u,g)$.
The extra waste on sites with one single hit and a triple of $U$
is at least $v(R-J)_+$ by the
[unsaturated count](Upper-Layers.md#a-further-count-on-unsaturated-four-sets).
Since $0\le J\le2g$,
$$
 v(R-J)_++\gamma J
 \ \ge\ \max\{\min(v,\gamma)R,\ vR-2g(v-\gamma)_+\}.
$$
On subtracting the bonuses we have exactly $-2\gamma e$,
the displayed extra amounts, and this last lower bound.
For a star centered in $U$ with $t$ exposed leaves use $k=j-t$,
for one centered outside use $k=0$. A triangle with any exposed
vertex has $\nu(k)=0$. Thus the extra can be included in computing
the rate per exposed endpoint **before** taking the minimum.

Use formula (3) of the one-mark count with this improved rate
and $R$, restricting $g$ to $t(u,g)\le H$ and $g\le\binom u2$.
When the rate vanishes the implementation may simply discard
the last nonnegative minimum. Otherwise the checker verifies
monotonicity of the last maximum in $g$, treating impossible
counts as having arbitrarily high cost. The value $10^8$ used
for those counts is only a sentinel in a minimum and can only
weaken a lower bound. As in (3) use $e_0=(a-s)_+$ and the upper
endpoints of $B,X$ for the nondecreasing part. Truncate $g$
also to $e_0$ when decreasing $e$. Minimize the remaining linear
term at an endpoint.

### The second count, with bonuses

Use also [formula (4)](Upper-Layers.md#where-the-remaining-edges-must-pay)
at any bonus. Keep exactly $e_0$ edges and use the same adjustment
$-2(b'-a)$ to the exposure bound from $B$. The waste can only
decrease. Every deleted edge decreases the full bonus by at most
$2\gamma$, so debit $2\gamma(b'-a)$.

In the recurrence for payments off $U$ use for a star of $j$
kept edges with $k$ inside $U$ the cost
$$
               W(m,j)-W(u,k)-\gamma D(j),
 \qquad W(m,j)=\binom{m-1}3-\binom{m-1-j}3 .
$$
A full triangle has one more unit of $D$ than a three-edge star,
and its payment exceeds the star count on $m$ points by $m-4$.
So for $j=3$ add also the minimum of zero and
$m-u-\gamma$ for $k=3$, or of zero and $m-4-\gamma$ otherwise.
This allows extra cases in the minimum. Retain only feasible
$g$ under the same triangle ceiling and use $I_H$ for the
independent triples. Discrete convexity and monotonicity in
the number of available vertices are checked for each list
used in balancing. The estimate and the preceding one can
be maximized before minimizing over the double hits.

At $u<6$ the table for (4) simply gives zero for the extra
cost beyond group payments minus total demand. This is valid
since the payments of each kept edge color on the full layer
exceed or equal its bonus. For a star use at least
$j\binom{m-1-j}2\ge45j$, and for a full triangle use at least
$3\binom{m-3}2$. The checker sometimes omits (4) entirely.

## Pairs of units

Use [the two-mark count](Upper-Layers.md#linking-the-layers)
on all $\binom y2$ pairs of units, with $q$ fixed colors, group
total $r$ and $e$ remaining edges on a given pair. Write $F$
for the shortage. In the elementary shortage estimate make
two changes.

* For $q=2$ take an unhit set of size $m-r$ when $r<m$, and
  use $I_H$ with at most $\min(e,\lfloor(4(m-r)+X_+)/2\rfloor)$ edges.
* For $q=1$ use the [mixed count](pair-overlap.md#repeated-hits-and-triangles).
  With $s$ unhit and $c$ singly hit points and $g$ edges among
  the unhit, require $t(s,g)\le H$. Let
  $k=\min(sc,e-g,4s+X_+-2g)$.
  The shortage is at least
  $$
   \left(2\binom s3-(s-2)g+t(s,g)\right)_+
     +\left(c(\binom s2-g)-(s-1)k+P(c,k)\right)_+ .
  $$
  As before minimize over $s=m-r+j,c=r-2j$, $0\le j\le\lfloor r/2\rfloor$
  and allowed $g$. Repeated points in excess of two hits may be
  replaced by new single hits for this relaxation.

Write $F_0$ for the resulting lower bound, including the old raw
comparisons. There is another useful price. For a remaining
ordinary edge color with $j$ edges set
$$
 \bar D(j)=\max_{0\le k\le j}D(k).
$$
This is two for a single edge, three for any longer star and four
for a full triangle. It bounds the value on every induced subgraph,
even though $D$ itself can increase on taking a substar. Let $D,\bar D$
denote sums over the remaining colors. Put
$$
 A_0=(3-q)\binom m3-r\binom{m-1}2-(m-4)e
                 +\mathbf 1_{q=1}\binom r3 .
$$
Then $F+\bar D\ge A_0$ by the signed deficit, treating every hit as
a different payment. For $q=1$ the extra term counts triples of
three hits after balancing to disjoint singletons, before edge
payments. For this same case there is a second lower bound on
$F+\bar D$. Use the preceding mixed formula with the first term
replaced by
$$
                       \left(2\binom s3-(s-4)g\right)_+ .
$$
Indeed the edge colors on the unhit triples pay at most $(s-4)g+\bar D$.
For a star with $k$ surviving edges the exact count is
$(s-2)k-\binom k2$. For a triangle subtract two instead of three.
In both mixed minima an actual list with points hit more than twice
can give the same lower bound by moving those further hits to
unused points. The lower bounds count hits separately, and triples
at a twice-hit point already meet demand.

Let $F_1$ be the largest of the new bounds and $F_0$. Keep the
[original discount](pair-overlap.md#several-hits-of-one-color)
$J=10S-D$, with $S$ the within-group pair count. Thus
$$
 F-J\ge A=A_0-\mathbf 1_{q=1}(10+r-m)_+\lfloor3r/2\rfloor,
                      \qquad -2e\le J\le15r .
$$
Combining the three inequalities with nonnegative prices
$\lambda,\mu$ of sum at most one gives
$$
 F-\lambda J+\mu\bar D\ge
 F_0-\lambda\min(15r,F_0-A)+\mu(F_1-F_0).
$$
These prices are **disc** and **dd**, respectively. For $r\ge m$
use the old truncation at $m$ with both $F_0,F_1$ zero. A price
on $r$ of at least $15\lambda$ suffices to cover any omitted
discount. The [tail and parity bounds](Upper-Layers.md#sums-of-upper-and-lower-tails)
use only the $y$ units. The selected pure copies below strengthen
the upper tail on $r$.

## Copies, assignments and the six-unit alternatives

Use the [same HM block lists](Upper-Layers.md#the-finite-list-of-bounds)
at seven and eight units with the [all-order ceilings](Unit-Blocks.md#uniform-bounds-in-all-twelve-orders).
The ceilings by number of distinct marked HM centers are respectively
$(12,13,14)$ and $(11,13,14,15)$. The two cases distinguish presence
of marked HM classes at seven, and at least five marked HM classes
at eight. At nine use [sixteen HM and seven marked](Coexistence.md#a-bound-in-all-twelve-orders),
at ten [eighteen and nine](Ten-Units.md). At most eight primary
pure HM classes are possible even at ten, since each mark occurs
in at most four distinct exceptions and each pure exception has
size five. At most one second copy per site is possible. Exchange
excludes larger multiplicity unless all centers agree, and then
[the two-hit bound](Shared-Crossings.md#a-compatibility-obstruction-lost-in-every-scalar-test)
at a unit in the exception suffices.

With one double use the [distinct center bound](marked-copies.md#result)
of $z-5$ for marked HM classes, all centers units. The total HM
bound $26-13+z-5$ follows from deletion. As in
[the common palette argument](Coexistence.md#a-common-palette-and-the-ordinary-cycle)
there are at most $2z-7$ pure classes and at most four distinct
pure exceptions. Charge also for at most four primary ordinary
HM exceptions through the double. In all profiles retain the
[majority bounds](thirtyfive.md#four-distinct-intersecting-exceptions)
for primary exceptions.

At six units [no $M_{40}$ or $M_{43}$ occurs](Upper-Erasure.md#theorem).
Use [the HM ceilings](Fourteen-Columns.md#six-units-in-all-twelve-orders)
of twelve without a marked HM center, thirteen with one. The
cases in the price table are as follows.

| Mode | Hypothesis | Selected pure copies | Units allowed to center mixed four-leaf stars |
|---|---|---:|---:|
| 0 | No marked HM and no pure exception | 0 | 2 |
| 1 | Pure exceptions, none repeated | 1 | 2 |
| 2 | A repeated pure exception | 2 at that site | 1 |
| 3 | A marked HM center | 0 | 0 |

Without a marked HM class there is no $M_{44}$ by the preferred
choice. At most two units center mixed four-leaf stars by
[unit columns](unit-columns.md#six-marks). There are at most four
primary pure colors and at most five pure colors in total by
[the common palette bound](Coexistence.md#a-common-palette-and-the-ordinary-cycle).
Thus at most two sites repeat. Also six times the number of
primary pure colors plus the sum of $k$ over nonpure ordinary
HM classes with $k\ge2$ is at most 24. For each unit consider
all these nonpure exceptions containing it, together with
**every** pure exception. They pairwise meet.

In mode 3, the [common block](Unit-Blocks.md#finding-a-block)
has six classes of types $O_{00},M_{tt},D_3$. It excludes every
mixed star at a marked center with a marked leaf, $D_2$ and
ordinary pure HM classes. There is just one marked HM copy and
every pair of marks is fixed at most once by the
[four-column witness](Fourteen-Columns.md#a-witness-outside-the-ordinary-restriction).

### The list at a unit

Let $P$ be the selected count in the table, zero in all other profiles.
At a unit let $p$ count selected copies whose exceptions contain it.
Then $p=0$ or $P$ and $\sum p=5P$. They give $p$ singleton groups
with no ordinary edges. Thus $c_1\ge p$ and $s\le4(c_1-p)+c_2$.
At six units each selected copy contributes one on **every** pair
of marks, so in the upper tail on group size use
$$
 r_{ij}\le P+(r_i-p_i)+(r_j-p_j).
$$
This gives $(y-1)\langle 2(r_i-p_i)+P-j'\rangle$ at a single
unit for the comparison with $2\langle r_{ij}-j'\rangle$.
Outside six units the assertion reduces to the old one.

At six units mark two or one possible centers as special in modes
0–2, padding if needed. Let $a,b'$ at a special unit count the
$M_{42},M_{41}$ groups, respectively. Then $a\le c_2,b'\le c_3$.
Different mixed four-sets at one unit are
[disjoint](split-traces.md#counting-distinct-traces).
Any four-set can occur at most twice by the two-hit bound on an
ordinary leaf. If it occurs twice, say with $j$ ordinary leaves,
their entire group is hit twice. No other double hits are possible
by [simultaneous deletion](Shared-Crossings.md#a-compatibility-obstruction-lost-in-every-scalar-test).
This justifies the list cases of the checker.

* Without a repetition $2a+b'\le5$, counting distinct marked leaves.
* With a repeated group of size two require $a\ge2$ and $2a+b'\le7$.
  With one of size three require $b'\ge2$ and $2a+b'\le6$.
  In the unit minimum prescribe exactly the $j$ double hits, removing
  these two groups before computing the list of single hits.
* With $p=1$ at most one distinct mixed four-set can occur, and
  only an $M_{41}$ can repeat by [the pure exception test](split-traces.md#result).
* With $p=2$ no such class can occur. Indeed the
  [four common names](Facet-Overlap.md#the-entire-four-mark-layer-is-forced)
  at the repeated site have only members containing at least two
  points of that site. A mixed class at a mark of the site would
  violate this if it served the site. If it misses the site it
  must have just the omitted index as its marked leaf. Use
  [the replacement at its trace](Facet-Overlap.md#four-leaves).
  Neither pure copy is changed, all missing-center survivors
  extend the trace by a mark of the site, and the replacement now
  serves the site while still having members with only one mark.
  This argument needs only the one repeated site, with either
  distinct or coincident ordinary centers.

For each $a$ retain the largest possible $b'$ since both allowances
have nonnegative prices. Charge all mixed four-leaf groups against
these lists. With six marks and a double take any two possible unit
centers for these four-leaf classes, including those with all leaves
ordinary. Just charge the numbers of their groups of sizes one
through four at those units. At higher supports use only the bound
of $z-4$ possible units for a size-four group.

Keep the [unit list prices](Upper-Layers.md#the-price-of-a-unit-list).
At most four singleton groups at any unit come from primary ordinary
HM classes. Each singleton of a second copy pays **singleton** like
a non-HM singleton. Two further prices **epa**, **epb** at $i=1,2,3,4$
use the quantities $(s-4i-c_2)_+$ and $(i c_1-s-4i)_+$.
For the first, charge $(e-i)_+$ to each HM singleton and $e$ to
any other singleton. Size-two groups remove at most one edge each
and larger groups none. For the second, pay $(i-e)_+$ on all
singletons except nonpure HM classes. At most four nonpure HM
singletons were exempted. These are
[positive-part comparisons](Shared-Crossings.md#a-single-inequality-on-every-layer).

## Class and layer totals

The [common checker](upper26_prices.py) uses the
[combined price convention](Upper-Layers.md#the-combined-price-and-the-certificate).
We spell out the adjustments for the double. Omit that point entirely
for the unit and unit-pair layers. Let $j$ be the number of unit leaves
or unit vertices of a triangle, $e$ the number of ordinary edges of
this class, $u=t-k$, and $M=\binom y2-\binom{y-j}2$. The following
are exact counts for the one- and two-unit comparisons.

| Class | Group size $s$ | Units with group $g$ | Fixed pairs $q$ | Unit pairs with group $g'$ |
|---|---:|---:|---:|---:|
| Ordinary star | 1 | $j$ | 0 | $M$ |
| Star at a unit | $u$ | $[u>0]$ | $j$ | $(y-1-j)[u>0]$ |
| Star at the double | $u$ | 0 | 0 | 0 |
| Triangle | $u$ | $j[u>0]$ | $\binom j2$ | $(M-\binom j2)[u>0]$ |

The no-pair row contributes zero. A double cannot center a four- or
five-leaf class by [repair](repair.md#exceptions-through-a-common-trace).
For $e>0$ the number of unit pairs with all these edges remaining
is $\binom{y-j}2$. Thus $r=sg'$ is the contribution to group totals,
and $g'\binom s2$ pays for the group part of $J$. The weighted
lower tails use the number of **unit** leaves at a marked center
and ignore that center if it is the double. For $D_2$ only the
case with two unit vertices has a suppression on a pair. The parity
and ordinary-star tail comparisons use the same substitution of $j$
for the marked leaf count.

Deduct the following forced payments from the full one- and two-mark
counts of [the original table](thirtysix.py).
$$
 \begin{aligned}
 &g\left(\binom m4-\binom{m-s}4\right)+(y-g)W(m,e),\\
 &q\binom m3+g'\left(\binom m3-\binom{m-s}3\right)
           +\binom{y-j}2((m-2)e-\nu(e)).
 \end{aligned}
$$
For a triangle use the [triangle count](Upper-Layers.md#counting-exposed-endpoints)
in place of $W$, and use zero for either edge term in the absence of
edges. These deducted quantities are the ones counted in the unit
comparison. Give the remaining one- and two-mark layers through the
double the separate prices **double1**, **double2** in $[0,1]$.
The demands there are $3\binom m4$ and $4y\binom m3$.
At three through five marks the demand for $i$ marks is
$$
 \left((1+i)\binom zi+d\binom{z-1}{i-1}\right)\binom m{5-i}.
$$
As before use any price in $[0,1]$ at each upper layer and charge
unforced payments at one. Over the unit layers the total number
of forced payments less the waste bounds their usable number.
Over pairs use the residual shortage directly. Ordinary independent
five-sets have no forced payment at all.

Use the [ordinary cycle cases](thirtytwo.md#hiding-classes-on-a-cycle)
and [path comparison](ordinary-paths.md#two-paths) with slack
$2z+d-1$. Case five discards the ordinary cycle test, retaining
the path comparison. At an entirely ordinary four-leaf trace
allow absence as an alternative to the presence of an ordinary
member. The former contributes to the inactive count instead.
The remaining graph, roster, deletion, group and pair prices are
combined exactly as in [the earlier bill](Upper-Layers.md#the-combined-price-and-the-certificate).

## Replay

The [certificate](upper26.txt) gives each row as $z,d$, mode,
cycle case, inclusive endpoints on $E,X,B,T$ in that order, and
$\gamma$. Remaining fields are named integer prices, at scale
$S=10^6$ with **one** implicit. At six units use the four modes
above. With seven or eight units use modes zero and one in the
specified order. Use mode zero elsewhere.

The class size results have separate replays in
[upper_triples.py](upper_triples.py), [upper_four.py](upper_four.py)
and [upper_hard.py](upper_hard.py). To include these checks, the
unit-block scripts and the joint rainbow replays, run
`leancap-run bash replay-order26.sh` with NumPy and python-sat 1.9.dev27.
For just this certificate run the
[integer replay](check_upper26.py) with NumPy installed. It checks
the two cross-list tables, the new four-cover samples and the
ordinary cycle test before checking the price rows.

~~~bash
leancap-run python3 -B check_upper26.py
~~~

The masks cover every possibility allowed by $E\le5b$, $0\le X\le2E$,
$\max(0,2m-2E+X)\le B\le\min(2m,(4m-2E+X)/2)$ and $0\le T\le2E$.
The last inequality uses an ordinary wedge of repeated color at
every triangle, with at most two wedges per edge on average in
each star or triangle class. The integer margin is ten times the
scaled gap between the required payments and their upper bound.
All 4,880 rows pass. The least numerator is 1,069,520 at six marks
with one double and 24 ordinary edges.
The [optional search](upper26_search.py) uses SciPy and HiGHS.
For example, a single numerical trial is

~~~bash
OPENBLAS_NUM_THREADS=1 leancap-run python3 -B upper26_search.py 6,0,0,2,28,28,5,5,3,3,0,14,4
~~~
