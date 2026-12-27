# Repairs on opposite sides of a deletion

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## At least three classes at sixteen

In a minimum-mass first failure at sixteen, **at least three classes
have size at most 936**. More precisely, at least three classes have
the following property for every point $x$. On some eleven points
avoiding $x$ they have at least nine members.

Call a class cheap if this property fails and assign it to a witnessing
point. Write $c_x$ for the number assigned at $x$. Then
$$
                 \sum_x(c_x-e_x)_+\le4.
$$
This holds for every simultaneous choice of the witnessing points.

Indeed reserve up to $e_x$ assignments at each point. If there are five
unreserved classes, select five. Delete their centers, padding to five
points by ordinary points, and remove the selected classes and the
reservations at their centers. There are enough ordinary points since
$W\le10$. Write $X$ for the deleted set and $h=e(X)$. We have removed
$5+h$ classes. The remaining $2+W-h$ classes on eleven points must
miss at least [85 incidences](losses-eleven.md). Each removed class
can repair at most eight. Thus $h\ge6$, forcing a double and four units
on the deleted points. But every removed class with even one surviving
member misses $X$ by intersection. The site $X$ needs seven classes,
whereas only $2+W-6\le6$ remain. One removed class therefore has zero
repairs, leaving at most 80. This is a contradiction.

The claimed count follows by subtracting $W+4$ from $W+7$. Every
large class is cheap by the [tail graph calculation](Triangle-Orders.md#charging-only-small-classes-at-sixteen).
The statement also catches small classes with diversity at most eight,
or whose exceptions all but one contain a common four-set.

## Equality restricts the assignments

With exactly three classes failing cheapness every mark must receive
all its reservations, since otherwise the positive excess exceeds four.
When there are exactly three small classes, assign all large classes
at maximum-degree points. Let $X$ be the four surplus centers, padded
to four points by ordinary points if necessary, and $h=e(X)$. Removing
the four surplus classes and all reservations there must repair at
least [44 incidences](Matching-44.md) on twelve points. In particular
$h\ge1$ since each large class allows at most nine repairs.

## Four classes are necessary

In fact **at least four classes have size at most 936**. The stronger
statement uses a different local test. Assign any classes to points
$x$ such that on *every* twelve-set avoiding $x$ the class has at most
ten members. Then
$$
                    \sum_x(c_x-e_x)_+\le3.
$$
This includes all large classes by the same tail calculation (at most
nine members), as well as any small classes of diversity at most ten.

Suppose four unreserved classes can be selected. Delete their centers,
padding as before to four points $X$, and put $Y=V\setminus X$.
Write $h=e(X)\le5$ and $w=e(Y)$. Remove the four selected classes
and the $h$ reservations at deleted points. Let $r_i$ count the members
of removed class $i$ entirely in $Y$, and put $R=\sum_i r_i$. The
$3+w$ retained classes on $Y$ give a saving with at most $R$ losses.
Hence
$$
                     44\le R\le10(4+h)\le90.
$$

Now turn to the twelve sites $X+y$. A color serving such a site must
have $y$ in every one of its members on $Y$. By the intersecting
bound of 330 on $Y$, the sum over retained classes of their shortfalls
from 330 is at most
$$
             (3+w)330-(792+330w-R)=198+R\le288.
$$
Thus no retained class serves three of these sites, since three common
points leave at most $\binom92=36$ members, costing 294. At most one
serves two, since two common points cost $330-\binom{10}3=210$.
Together they serve at most $4+w$ incidences on the opposite sites.

For a removed class charge the number of opposite sites it misses.
Since opposite demand totals $12(1+h)+w$, the entire charge is at most
$$
                12(4+h)+(4+w)-12(1+h)-w=40.
$$
A positive $r_i$ costs at least seven, two or more cost at least eight,
and nine or more cost at least nine since a fixed four-set has only
eight extensions in $Y$. Thus at most five terms are positive.
Four terms give at most 40 repairs. With five terms a singleton gives
at most $1+4\cdot10=41$, and without a singleton every term must cost
exactly eight, so each is at most eight. All cases contradict 44.

In particular for the original large classes, with cap nine instead of
ten, even a singleton among five allows at most 37 repairs. This
argument makes no assumptions on the intersections between repair
lists, or on how a color is used on the intermediate layers.

## The eleven-point test works at all twelve orders

For $16\le n\le27$ the positive excess of cheap assignments, defined
using eleven points as above, is at most $n-12$. In particular **at
least three classes have size at most triangle size at every order**.

Here and below we use two elementary details of the
[large-class list](heavy.md#two-four-sets-suffice-above-triangle-size).
On eleven or twelve points off the center at most eight or nine
exceptions survive, respectively. Moreover if at least five survive,
all but at most one contain a fixed four-set. To check both, let
$m=n-4$ and use the notation for the two covering vertices in the
[tail calculation](Triangle-Orders.md#charging-only-small-classes-at-sixteen),
ordering $a\ge b$. For $b\ge2$ we have
$$
 P\le\binom{m-2}2+2(m-4)+\binom{m-4}2
$$
but need the sharper exact formula. The following short loop gives
the full numerical check, with zero for invalid binomial coefficients.

```python
from math import comb
def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0
for m in range(12,24):
    for a in range(2,m-1):
        for b in range(2,a+1):
            for k in range(b+1):
                for e in range(2):
                    v, g = a+b-k, a+b+e
                    if v > m-2 or g > m:
                        continue
                    P = (B(m-2,2)+B(m-2-a,3-a)+B(m-2-b,3-b)
                         +(1-e)*B(m-2-v,4-v))
                    assert P+g <= B(m,2) or g <= 4
```

Indeed $P$ counts four-vertex covers according as they contain both,
one or neither covering vertex. Thus for $g\ge5$ one covering vertex
meets all but at most one edge. This also bounds survivors by the number
of points remaining outside the common triple.

Suppose we select $s=n-11$ unreserved classes, delete their centers
and pad as before to an $s$-set $X$. Remove those classes and the $h$
reservations there. Set $Y=V\setminus X$, $w=e(Y)$ and let $p$ count
removed classes with a member on $Y$. The $2+w$ retained classes
require at least 85 repairs, so $p\ge11$. In fact every retained class
has a member on $Y$. The sum of their shortfalls from the intersecting
bound 210 is at most $8p-42\le8(16+10)-42<210$.

Consequently only the $s+h-p$ removed classes with no member on $Y$
can serve $X$. For $s\ge10$ minimality of the order requires at least
$s-8+h$ classes on $X$ (complete by stars as in [the reduction](heavy.md)).
This gives $p\le8$. For $5\le s\le8$ the heaviest five points of
$X$ have weight at least $h-(s-5)$, so $p\le2s-6\le10$.

At $s=9$ the latter bound gives $p\le12$. Each retained class has
size at least $210-(96-42)=156$ on $Y$, so has at most one common
point there. On each $X+y$ we need $2+h+e_y$ classes by the
ten-point bound. Beyond the $9+h-p$ classes empty on $Y$ only classes
whose entire $Y$ restriction contains $y$ can help. Summing over $y$
gives
$$
             11(p-7)+w\le2+w+\sum_{i=1}^p t_i,
$$
where $t_i$ counts common points of the $i$th positive repair list.
Every list of eight has $t_i\le3$, since four points have only seven
extensions. Also $t_i\le3+(8-r_i)$ for every smaller positive size
$r_i$. Hence $\sum t_i\le11p-85$, contradicting the display.

## Seven simultaneous lists

On twelve points, **any seven** lists of the following form together
retain at most nine sites for some perfect matching. Each list consists
either of at most four arbitrary sites or of extensions of a four-set
and at most one arbitrary site. Retention means containing no matched
edge. Count with multiplicity.

Let $q$ be the number of extension lists. There are at most $28-3q$
individual sites. For $q\le5$ use the [mixed table](mixed-lists.md).
For six and seven use [seven_lists.cpp](seven_lists.cpp), compiled
with `g++ -O3 -march=native seven_lists.cpp -o /tmp/seven-lists`.
The same [pool inequality](mixed-lists.md) applies with ten and seven
individual sites respectively. The call with zero mask imposes no
extra trace, since the matching generator leaves its bitset empty.

Enumerate canonical prefixes through six rows by the existing
[mask procedure](matching_sites.hpp). A lexicographically least full
list has least prefixes, since any improvement of the prefix could be
extended by appending the transformed remaining rows. At seven we need
only enforce nondecreasing masks and first representatives in cells.
The six-row test checks all 163161 prefixes. Of 16723961 final extensions
only 1307 lack a matching hitting every row. Test the pool inequality
on those, since seven individual sites alone suffice for the others.
Both failure counts are zero.

## Consequences at twelve surviving points

The [opposite eight-point calculation](Opposite-Eight.md#theorem)
now gives a fourth small class through order 26. We record the
intermediate bounds here.

Select $s=n-12$ unreserved large classes if possible and delete as
above. Define $p$ as before. The matching result and the
[ten-loss theorem](ten-losses.md) force $p\ge8$. The retained classes
have total shortfall from 330 at most
$198+9p$. For clarity when $p$ might exceed fourteen, let $z$ count
retained classes empty on $Y$. For $s\ge10$ minimality on $X$ gives
$p\le8+z$, so $330z\le198+9(8+z)$ forces $z=0$. For $5\le s\le9$
the heaviest five give $p\le2s-6+z$ and the same conclusion. For
$s=4$ use the original argument.

Thus **at least four small classes are necessary at 16, 17 and 18**.
Indeed at 17 and 18 the upper bounds on $p$ are four and six.
At 19 and at 22 through 27, three small classes force exactly eight
positive lists. At 19 all seven deleted points must be marked, since
the two outside the heaviest five must both have weight one.
At 22 through 27 the classes empty on $Y$ must constitute an optimal
cover on $X$. In particular there is no spare class in that cover.

## Testing one exceptional family at sixteen

Suppose exactly four classes are small. Every mark is fully reserved
by large classes, since otherwise there are four unreserved large
classes. Fix the three unreserved large classes. Take a small class
$F$ and **any** point $x$. Delete the three centers and $x$, padding
to four by ordinary points. Drop the three large classes, the
reservations at deleted points and $F$. On the twelve remaining points
$Y$ the restriction of $F$ cannot have any of these descriptions.

1. At most fourteen members.
2. All but at most two members contain the same pair.
3. Two four-sets suffice to cover the members by their extensions.

Indeed the special list then has at most 122 entries and the remaining
removed lists at most nine each. If any retained class is empty on $Y$,
put $F$ back instead of that class. The repair cost is now at most 72.
The opposite-site count with shortfall at most $198+72$ allows at most
five positive removed lists, contradicting the seven-list theorem.
Thus assume no retained class is empty. Total retained shortfall is
at most $198+122+72=392$, so at most one retained class can serve
two or more opposite sites. Even that one serves at most five.
The charge budget on removed classes is therefore at most 43.
Six positive lists would all have to be singletons except possibly
one costing eight, with at most eight entries. This falls short of 44.
Thus at most five lists are positive. Without $F$ the seven-list test
already works, so there are at most four other positive lists.

If $q$ of the others use a four-set plus an outlier, the other lists
together cost $q$ four-sets and at most $16-3q$ individual sites.
For case 1 add fourteen sites and use the first row of the
[mixed table](mixed-lists.md). For case 2 prescribe the pair and add
two sites, using its pair row. For case 3 add two four-sets, using the
six-list test at $q=4$ and the mixed table otherwise. Every case
contradicts ten losses on every matching.

Consequently on **any projection obtained by deleting a subset of
the three unreserved centers**, the following caps hold for each
small class. Choose $x$ in that projection at maximum degree and apply
the test above, since $Y$ is contained in the projection and avoids $x$.

| points | 16 | 15 | 14 | 13 |
|---|---:|---:|---:|---:|
| maximum size | 874 | 671 | 516 | 374 |

The last three bounds follow from the
[fifteen](wide-fifteen.md), [fourteen](wide-fourteen.md) and
[375](size-375.md) theorems, choosing a vertex of the defining triple
for a triangle. For sixteen repeat the [variance and shadow proof](Sixteen-Triangles.md#large-small-classes)
with $875\le f\le936$. For every $g\ge15$ allowed by the shadow
bound, use the upper degree bound $D=1365-K(g,10,4)$ in place of 430.
When the variance inequalities do not contradict, the two-point test
at charge 490 forces two points each missing at most one exception.
Their pair misses at most two. Run `python3 -B four16.py` for the
[integer checks](four16.py).

## At mass nine at least five classes are small

Use the [mass-nine candidate bounds](marked-supply.md), including
$k\le4$. The first cap above deducts $4(936-874)$ from the original
slack. If $u>k$, reserve HM first and delete the center of an
unreserved HM class. By the [assignment rules](marked-supply.md)
its center is ordinary or a unit. At a unit delete also the reserved
HM class. Allowing a companion even at an ordinary point only
increases room, by the HM charge plus one. Deduct $4(731-671)$
from this projected allowance. Divide the two slacks by 27 and 20
respectively, rounding down, to bound the same original number of
[extra charge units](triple-mass.md#two-further-charges-under-restriction).
The checker takes the smaller available bound. No candidate passes
the [four-class mixed test](triple-units.md#charging-four-remaining-classes).

## Two exceptional families together

At sixteen with mass nine, **at least six classes are small**.
We exclude five. Write $U=u-k$ as before and reserve the large
classes up to the mark weights, HM first. There are eleven large
classes. Thus the number of unreserved large classes equals two
plus the number of uncovered weight units. It is at most three
by the twelve-point test. Fix two unreserved classes.

Project away any subset of their centers, and call a small class
eligible on this projection in the following cases.

* P means contained in a triangle. Choose a triangle vertex as center,
  leaving its opposite pair in every exception.
* T means that at some center a triple occurs in all but at most two
  exceptions.
* S means at most fourteen exceptions at some center.

We first show that two eligible classes cannot coexist for the
combinations PP, PT, TT, TS, SS. This holds also for PS if at most
one large class has more than four exceptions.

If the large classes pay all marks, delete the two fixed centers
and both chosen centers, padding to four points, and drop both
exceptional classes, both fixed classes and reservations there.
If there is an uncovered unit and one chosen class can be placed
away from it, use just that class with **all three** unreserved
large classes. This is the one-family test above, with the same
proof since no deleted point is unpaid. Otherwise both centers are
the unpaid point. Delete that point with the three surplus centers
and drop both classes, one as the missing reservation. All these
procedures leave the required $3+w$ retained classes on twelve
points. When a triangle meets the other prescribed triple choose
the deleted triangle vertex in the intersection, leaving at most
two sites of the T list. For two intersecting triangles delete
two vertices so one triangle vanishes (for identical triples take
distinct vertices). In the uncovered-unit case use the one-family
test whenever a triangle is available. Thus the only joint pair
prescriptions needed are disjoint. A trace meeting the deletion
disappears, leaving only its individual outliers.

Here are details of the simultaneous test. Each special list has
size at most 120. If a retained class is empty, exchange it with
one special class. This leaves only one special list and at most
seven ordinary large lists. If another retained class is empty,
exchange again. The earlier opposite-site and matching proof excludes
both outcomes. With no empty retained class the total shortfall is
at most $198+240+7\cdot9=501$. The bonus over one opposite site per
retained class is at most four in total, since bonuses 1, 2, 3, 4
cost at least 210, 294, 322, 329 respectively. Thus the charge
budget is at most 43. Six positive lists would cost at least 42,
leaving room for only one nonsingleton of at most eight entries.
We need 44 repairs. Hence at most five lists are positive.

If one special list is empty use the earlier one-family table.
Otherwise at most three large lists are positive. A retained class
serving four opposite sites can be exchanged for a special class,
since its restriction lies in a four-set extension list. This leaves
at most three large lists, one additional four-set and one special
list. The mixed table works for each number $q=0,1,2,3$ of long
large lists, with $q+1$ four-sets and at most $12-3q$ individual
sites before adding the special list. Hence we may assume the bonus
is at most two (two bonuses of two cost 588). The charge budget
is now 41.

For disjoint prescriptions the following additional allowances are
certified by [opposite_pairs.cpp](opposite_pairs.cpp). Compile with
`g++ -O3 -march=native opposite_pairs.cpp -o /tmp/opp && /tmp/opp`.
Fix the pair on the first two points and the other prescription on
the next two or three. Append four-sets by the same cell rule, now
splitting cells also by the prescribed sets. Apply the pool inequality
above over matchings meeting both prescriptions.

| traces | no four-set | one | two | three |
|---|---:|---:|---:|---:|
| PP | 17 | 12 | 7 | 2 |
| PT | 21 | 15 | 9 | 7 |

Run `python3 -B two16.py` for the [joint check](two16.py).
The large list options record upper size and upper common intersection
as $(1,5),(4,4),(8,4),(9,3)$. The last two cover a pure pencil and
a pencil with an actual outlier respectively, for lists of size at
least five. An actual outlier precludes four common points when four
or more distinct pencil members remain. For each special list divide
sizes at 1, 8, 36, 120, using upper common intersections 5, 4, 3, 2.
Discard combinations below 44 repairs or above 41 opposite charge.
For each surviving combination the checker finds a mixed-table row,
allowing a class with four common points to be counted as a four-set
instead. In this last substitution the bin must actually guarantee
four common points. For lists in the bin 2 through 8 with fewer than
four common points one must also test the smaller intersection.
This is included by the next bin, which allows the same lists up
to the larger size bound without the four-set option. Equivalently
choose the bin by common intersection first, capping the size by the
special allowance and grouping all intersections of at most three
when the size cap is already reached.

## Closing five at mass nine

If $U\ge2$ take two unreserved HM classes. Coincident centers fail
the repeated-deletion room test. For distinct centers the fourteen-point
theorem makes every projected small class of size at least 517 eligible
as P or T. Hence at most one reaches 517. This costs
$4(558-516)=168$ from the projected room. Allow two HM companions
except when $U=3,k=4$. In that case choose two with at most one
companion. Indeed three companions would mean three repeated marked
centers. By the [block argument](Ten-Units.md) at most one singleton
block exists (only five noncenters), and each nonsingleton block
allows only one extra copy. Three repeated centers would require at
least five centers. This selection gives room strictly below 168.
For $U=1$ include that HM among the fixed two and project away just
its center. The analogous fifteen-point bill $4(731-671)=240$ exceeds
room even allowing a companion.

For $U=0$ use the original ground. The shadow and variance calculation
in the checker gives P, a common triple, or at most fourteen exceptions
from size 897. At size 896 it gives the same alternatives with seventeen
exceptions. The upper diversity range has two common points with more
than 202 exceptions, forcing the triangle as in the earlier proof.
At most two classes reach 897 since only PS can coexist. This costs
$3(936-896)=120$. The only surviving parameters have $d=0$ and
less than 54 slack left. At most one four-leaf class is long, so PS
also fails. Four classes now cost 160 and less than 27 slack remains.
Every large list therefore has size at most two.

In this last case the simultaneous test permits seventeen instead of
fourteen individual sites. With both specials positive there are at
most six further sites from large lists. Two short lists give at most
40 sites, and one with P or T fits the pair or triple row. In the
exchange with a retained four-set the short case costs at most 23
sites beside one four-set. With only one short list positive there
are at most eight other sites. The same bounds apply after exchanging
an empty retained class. Thus at most one small class reaches 896,
costing $4(936-895)=164$, more than the original room.

## Six and seven at mass nine

Run `python3 -B high16.py` for the [remaining charge checks](high16.py).
For $j\ge6$ no two unreserved HM classes share a center by the repeated
room test. At $U=3$ we have $k=4$ and at most two companions as above,
giving negative room. Otherwise delete all $U$ centers. When $k=4$
at least $h-1$ retained HM classes lose a leaf for $h$ companions,
since at most one repeated block is a singleton. This excludes seven
small classes. With six and $U=2$ the fourteen-point room is at most 51.

Here at least five of the six projected small classes have size at
least 517, since each failure costs 42. They admit P or T. The
three-trace selection proved below applies directly, fixing **both**
unreserved HM classes. Indeed there are ten large classes, and hence
one or two unpaid units. Every selection below uses all unreserved
large classes and so deletes both projection points. This excludes
$U=2$.

The surviving tuples $(d,a,u,k)$ are
$(0,5,5,4),(0,6,4,3),(0,6,4,4),(1,4,5,4)$.
In particular at mass nine exactly six small classes are necessary.

## A bound without classifying any family

Fix **any** four-set $X$ at sixteen and let $Y$ be its complement.
Write $h=e(X)$ and $w=e(Y)$. Among all the classes let $3+w+p$
have nonempty restriction to $Y$. Then
$$
                         1\le p\le5.
$$
Indeed the lower bound follows from the twelve-point theorem.
For each nonempty restriction of size $r$ let $t$ be the size of its
common intersection. The total shortfall from 330 is at most
$198+330p$. For $t\ge2$ we have
$$
  330-r\ge330-\binom{12-t}{5-t}\ge\tfrac{329}4(t-1).
$$
The $4+h-p$ empty restrictions can each serve at most twelve
opposite sites. The others can each serve at most $t$. Thus
$$
12(1+h)+w\le12(4+h-p)+(3+w+p)+4(198+330p)/329 .
$$
This fails already at six and the gap increases. In any proposed
deletion retaining $3+w$ classes we can therefore exchange empty
retained classes for positive removed ones until exactly $p$ positive
lists remain to repair the deficit. The particular exchanges are free.

## Three simultaneous traces

Suppose the proposed deletion has at most three special lists of
types P and T as above, the others being large-class lists. Assume
each surviving pair is disjoint from all other prescribed traces.
We include here lists reduced to at most two individual entries upon
deletion of a trace point. Then the deletion is impossible.

First exchange empty retained classes, preferring to return special
lists to the cover. With at most two special lists use the joint
test above. In using that test a vanished pair contributes nothing
and a vanished triple leaves at most two individual entries. These
can count as a short large list. With three genuine prescriptions
the new budgets for additional individual entries are as follows.

| traces | no four-set | one | two |
|---|---:|---:|---:|
| PPP | 12 | 7 | 2 |
| PPT | 14 | 9 | 5 |
| PTT | 15 | 9 | 5 |
| TTT | 12 | 7 | 2 |

Run `g++ -O3 -march=native opposite_three.cpp -o /tmp/op3 && /tmp/op3`.
The [checker](opposite_three.cpp) appends triples first, then pairs
avoiding the previous traces, then four-sets. Each step uses the
first representatives in cells. Filter each matching pool to meet
the third prescription before testing the first two. With two
four-sets the four rows have 960, 1212, 5695 and 63040 cases.
If at most four lists are positive we need at most one additional
large list. With $b$ triples we need $2b+4$ individual sites or
$2b+1$ beside a four-set. Both fit.

Suppose five lists are positive. If a special restriction or a
retained class has four common points, use it as a four-set list,
exchanging it for a special class in the latter case. This leaves
two prescriptions and at most two other large lists beside that
four-set. With $q=0,1,2$ long large lists the individual requirement
is at most $8-3q$ plus twice the remaining triple count. The PP,
PT and TT tables all suffice at $q+1$ four-sets.

Otherwise the three special restrictions have at most three common
points each. The retained shortfall is at most
$198+3\cdot120+2\cdot9=576$. Since no retained class has four common
points, the bonus is at most three (two bonuses of two cost 588).
If it is three, a retained class has three common points, or there
are three bonuses of one, which would cost 630. In the former case
there must also be a retained class with two common points, costing
at least 504 together. That would require the removed lists to have
total size at least 306. In particular **all three** special lists
then exceed 36, and have at most two common points apiece. The sum
of the five common intersection sizes is at most $6+10=16$, whereas
the opposite budget requires at least $60-(39+3)=18$.

Thus the bonus is at most two. We need at least 19 common points
counting multiplicities. This forces equality in $3+3+3+5+5$.
Prescribe the actual three common triples and pay two individual
sites. The TTT row applies without any disjointness condition.

## Mass nine is impossible at sixteen

Run `python3 -B nine16.py` for the [final comparisons](nine16.py).
For the four remaining rows fix one unreserved large class, choosing
the unreserved HM when $U=1$. In that case project away its center.
Room at fifteen is at most 110, so at least five of the six small
classes reach 672 since two failures cost 120. They admit P or T.

If $U=0$, the original room is 25. All large lists have size at most
two since $d=0$ and the long surcharge is 27. Every small class has
size at least 911. The same variance and shadow calculation now gives
P, an exact common triple, or at most twelve exceptions. Hence we
can select three classes all of type P or T, or three all with at
most twelve exceptions. In the latter case the five-list bound alone
suffices as $3\cdot12+2\cdot2<44$.

### Choosing the traces together

Here is the selection detail for all three grounds (fourteen, fifteen
and sixteen). The ten large classes have $1+b$ surplus classes where
$0\le b\le2$ is the number of unpaid weight units. Use all these
surplus classes, so every projection point is deleted. It suffices
to find $3-b$ further classes beyond the reservations at the chosen
centers. Use at most three further classes in total. This leaves at
most four distinct centers, since any extra class paying an unpaid
unit below shares its center with another choice. Pad the centers to
four points with ordinary points.

For three short lists no trace condition is needed. With $b=0$
take all three. With $b=1$ use two with paid centers if possible.
Otherwise take all three, since at least two centers coincide at
the unpaid point. With $b=2$ take one with a paid center if possible.
Otherwise two centers coincide at a point short by one, or all three
are at a point short by two. Take two or three respectively. This
last rule works for P and T as well. A triangle can always choose a
paid center, so in the coincidence cases only T is needed.

We can now assume **at least four P or T choices**. Indeed we have
at least five on fourteen or fifteen points. On sixteen, if three
short lists are unavailable, at least four of the six classes admit
P or T. Fix one description per such class. A P has a choice of
center in its triangle. Its opposite pair vanishes if another vertex
of the triangle is deleted. A T has a fixed center and a prescribed
triple, leaving at most two individual sites if that triple is hit.

If there are three T choices, use the rule for three short lists.
Triples need no disjointness from one another. Otherwise there are
at least two triangles.

* With $b=0$ choose two triangles and one T if a T is available.
  If a triangle meets the triple, center it at a point of that
  intersection **first**, killing the triple. If there is no such
  intersection, both pairs already avoid the triple. In either case
  the second triangle can kill the first pair by centering in it if
  they meet. With three triangles, put two that meet first if
  possible. Center one at a shared vertex and the other at a
  different vertex, so the latter pair vanishes. The last triangle
  has at most one live pair to avoid and can kill it if necessary.
  Three disjoint triangles work in any order.
* With $b=1$ let $v$ be the unpaid point. Two disjoint triangles
  work at paid centers. If two meet at a paid point, use that point
  for one and a different paid point for the other, killing the
  latter pair. Otherwise every two triangles meet exactly at $v$.
  If there are three, center all three at $v$, leaving disjoint
  pairs. If there are just two, there are at least two T choices.
  Two paid T choices suffice. Otherwise use a T centered at $v$
  together with the two triangles centered there. If the triple
  meets one of their remaining pairs, move that triangle's center
  to the intersection. This kills the triple and the moved
  triangle's pair, since $v$ is still deleted.

The order matters. A triangle meeting two live triples at different
vertices need not admit a center that kills both or leaves a pair
disjoint from both. The selection above avoids asking it to do so.
The independent [selection check](trace_selection.py) tests the
counterexample and the PPP and PPT choices, with zero or one unpaid
unit. It fixes the unpaid point when present and labels the new
vertices of each successive triple in order of first appearance.
For PPT it ignores deletion of the paid T center or takes the
forced T center to be the unpaid point, as appropriate.

### Matching before payment

There is a second proof which works with **any three** choices of
P or T, even if only one triangle is flexible. This repairs the
arbitrary-order rule without needing a fourth candidate. For example
with fixed triples 034 and 156, centering 012 at 0 leaves 12
meeting 156, and centering at 1 gives the reverse obstruction.
Instead use the three edges 03, 56, 12.

Record the whole triangle for P and the prescribed triple for T.
Any three triples admit a matching hitting each in an edge. Take a
shared edge first if there is one, then hit the remaining triple
unless already hit. Otherwise the three triples have union at least
six by inclusion-exclusion, and Hall gives two representatives per
triple. Center each P opposite a witnessing edge. Every live pair
then equals such an edge. Every live T still contains one. This
property survives passing to a subcollection and deleting centers,
since destroying a trace leaves only the outliers.

More generally let $j$ be the number of small classes, $d_x$ the
unpaid weight at $x$ after reserving large classes, $b=\sum d_x$,
$r=7-j+b\le3$ the number of excess large classes and $q=4-r$.
Use $j-3=q+b$ oriented choices (here $j=6$). If $a_x$ count their
centers then $\sum(a_x-d_x)_+\ge q$. Allocate exactly $q$ positive
excess units among these points without exceeding those bounds.
Take the allocated choices and also $d_x$ further choices at each
used point. These occupy at most $q$ points. Add all excess large
centers, which have no unpaid weight, then pad to four with ordinary
points. At deleted weight $h$ and deleted debt $D$, drop the
$r$ excess classes, $h-D$ reservations and $q+D$ choices, exactly
$4+h$. This also covers two unpaid units at the same point.

Use [at most four positive lists](Lower-Cores.md#theorem) after
exchanges. With three live prescriptions including a pair, hit
them with the chosen matching. At most four outliers and at most
five entries of the fourth list survive. With three T use the TTT
row above. With two live prescriptions the only new case is an
overlapping pair and triple. The [independent check](trace-audit/pools.cpp)
allows respectively 17, 12, 7 individual entries with zero, one,
two four-sets, against a bill of at most 10, 7, 4. Equal pairs
merge. With disjoint pairs, two triples or at most one prescription
use the previous tables. Vanished prescriptions cost at most two
individual entries each in place of large lists. This proves the
contradiction without assuming separation of a pair and a triple.

Sections 3–6 of the [independent proof](trace-audit/Trace-Audit.tex)
extend this to four and five choices, including nonmatchable
four-triple systems. [Replay instructions](trace-audit/README.md)
cover the matching pools, payment cases and size checks.

The three-trace result now contradicts the proposed saving. Neither
nine units nor one double with seven units can be a minimum-mass
first failure at order sixteen.
