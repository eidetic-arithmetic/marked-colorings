# Simultaneous triangle losses at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**A minimum-mass first failure at sixteen cannot have ten unit marks.**
We count the classes of size at most 936 among the seventeen maximal classes.
We use the classification and choice of maximal classes of [the link argument](link.md).
The statement concerns sizes of whole classes, independently of how many
names remain after reading lower layers.

## A sharp restricted loss theorem

On $n\ge10$ points with $W\le10$ unit marks, take $n-9+W$ families,
each a star or a triangle (at least two of three fixed points), with
at most six triangles. They miss at least **81** incidences of the demand
$1+e(S)$ on five-sets. Four disjoint triples on thirteen points without
marks attain this, since a missed set takes one point per triple and the
remaining singleton.

Cancel a star against each mark admitting one. If $w$ marks and $t$
triangles remain, there are $r=n-9+w-t$ stars, all centered outside
the remaining marks. Delete their centers and pad the deletion to $r$
distinct unmarked points if $m=n-r\ge10$ (there is room since $w\le10$).
Otherwise use only $n-10$ stars for deletion and pad likewise, retaining
the other families. On ten points each complementary pair costs at least
one loss by intersection, giving 126. On eleven points use the
[85 bound](losses-eleven.md). On larger grounds each restricted triangle
can be enlarged to a triangle, padding the defining triple if necessary.

For $m=9+t-w$ let $H(S)$ count triangles hitting $S$. Count every zero
once and, for each mark, every incident set with $H\le1$ once more.
The minimum of this lower estimate over marks uses the $w$ cheapest
points. These are the resulting minima over triangle systems.

| $t$ | shapes | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|
|2|4|121|||||
|3|16|134|108||||
|4|93|96|128|81|||
|5|651|42|112|105|108||
|6|6363|17|87|168|192|180|

Run `g++ -O3 triangle_sixteen.cpp -o /tmp/tri16 && /tmp/tri16`.
The [enumerator](triangle_sixteen.cpp) sorts point incidence masks and
minimizes over permutations of triples. Add a triple in every possible
multiset of three available masks, allowing repeated triples. Keeping
support at most $9+t$ at each stage is exhaustive by induction. At equality
some point occurs only once since $3t<2(9+t)$, so remove its triple last
in the reverse construction. Below equality any triple can be removed.

## Large small classes

An original small class of size $900\le b\le936$ either lies in a
triangle or admits a center with at most 14 exceptions or with a common
triple in all exceptions. Indeed take a maximum degree center and write
$g$ for its exception count. Complement shadows off the center require
$K(g,10,4)\le465+g$ in the [shadow notation](thirteen.md).
For $15\le g<250$ the two-point shadow test `force_points` forces three
common points. For $250\le g\le286$ it forces two. A member through
the center missing both could meet at most
$\binom{13}3-\binom93=202$ exceptions, forcing the triangle.

For larger $g$ the shadow gives maximum degree at most 430. Every
degree is at least $b-731$ by [projection](projection.md) onto fifteen
points. With mean $D=5b/16$ the sum of squared deviations satisfies
$$
\frac{1001}{182}(490b^2/4368-28b)
\le \sum_x(d_x-D)^2\le16(430-D)(D-b+731).
$$
Indeed the disjointness quadratic form vanishes, with constant eigenvalue
462, point eigenvalue $-210$ and remaining eigenvalues at least $-28$.
The squared point projection is the degree variance sum divided by
$\binom{14}4$. The upper bound follows by multiplying the two degree
bounds after subtracting each degree from the upper endpoint and the
lower endpoint from each degree. The bounds contradict throughout.

## Deleting surplus Hilton–Milner centers

Run `python3 -B ten16.py` for the [integer checks](ten16.py).
Use [ten-unit candidates](Ten-Units.md) with $k\le6$. They have
$j=4,5,6$ small classes. Two unassigned HM copies at one
center are impossible by the [repeated deletion](mass-ten.md) with
one possible companion. Delete all $U=u-k$ unassigned centers with
their $h$ marked companions, allowing $U+h$ lost incidences. For $k=6$
at least $h$ surviving HM classes lose a leaf, and for $k=5$ at least
$h-1$ do. Indeed there are respectively zero or at most one singleton
blocks, and at most one extra copy per nonsingleton block. Each such
loss reduces the HM cap by $1+\binom{16-U-6}3$.

The resulting capacity test leaves only $j=4,5$. For $j=5$ it gives the rows below.
For $u=6$ revert to the original ground after this test. Otherwise
use the projection. The columns $d,a$ count other large classes without
and with four common exception points, respectively.

| ground $p$ | $u$ | $d$ | $a$ | maximum slack | minimum small size |
|---:|---:|---:|---:|---:|---:|
|16|6|0|6|36|900|
|15|7|1|4|10|721|
|15|7|0|5|45|686|
|14|7|0|5|13|545|

The last column subtracts slack from the individual caps 936, 731,
558. By the preceding lemma and the [fifteen](wide-fifteen.md) and
[fourteen](wide-fourteen.md) point theorems, on any final $m\ge10$
points each small class outside a triangle can be replaced by a star
at cost at most $\binom{m-3}2$ surviving exceptions. Indeed either a
triple is common or there are at most 20 exceptions.

Keep the $t$ triangular small classes. If none, keep one arbitrary
small class and put $t=1$, which always ends on ten points. Replace
all other classes by stars at their designated centers on the $p$ ground,
using a dummy star if a large center disappeared. Apply the cancellation
and deletion above with the surviving marks (the HM deletion removed
$U+h$ classes and $h$ marks). Count only exceptions on the final ground.
Including previously deleted HM copies, the total repair budget is at most
$$
u+12d+2a+(m-6)\left\lfloor\frac{\text{slack}}{
\binom{p-7}2+2-(p-5)}\right\rfloor+(5-t)\binom{m-3}2.
$$
Indeed the [large-class list](link.py) gives at most twelve exceptions
for type $d$. Each type $a$ with three or more exceptions costs the
denominator in capacity by [projection of four-leaf classes](paid-centers.md)
and retains at most $m-4$ exceptions. This budget is strictly below
the loss bound for every $10\le m\le9+t$, using the stronger of the
two bounds at eleven. In particular at $t=4,m=13$ even the row with
45 slack allows only $7+10+14+45=76$ repairs. This excludes $j\ge5$.

## The four-class case

Here the indispensable constraint is the [mixed loss test for four
classes](triple-units.md#charging-four-remaining-classes). Leave all
four small classes untouched in that test. On the ground $16-U$ divide
the available room by the long-list gap and round down. This bounds
the number of long lists plus the extra charge units among $d$ by the
[two projection charges](triple-mass.md#two-further-charges-under-restriction).
Apply `possible` with that limit and base $u+2(a+d)$, just as in
[the mass count](mass-ten.md). The only rows left have $d=0$ and
$(u,a)=(6,7),(7,6)$, the latter with $U=1$.

In both rows at least six of the four-leaf lists are long. Indeed for
$0\le q\le5$ long lists the individual allowance is
$s=u+2a-2q\le20-2q$. Then $s+7q<85$, the twelve-point mixed table
excludes the pair, and $s+3q\le25$ fails the thirteen-point cycle test.
This necessity concerns the original lists, so we may charge it on
either ground.

* For six HM classes take the original ground. The available slack drops
  from 173 to at most $173-6\cdot27=11$.
* For seven take the fifteen-point projection. The slack drops from at
  most 135 to at most $135-6\cdot20=15$.

Thus every small class has size at least 925 or projected size at
least 716 respectively. Repeat the triangle reduction, now with budget
$$
u+a(m-4)+(4-t)\binom{m-3}2.
$$
At $m=10$ this is at most 111. At eleven for $t=2,3,4$ it is at most
111, 83, 55 respectively. At twelve for $t=3,4$ it is at most 98, 62.
At thirteen it is at most 69. Each falls strictly below the corresponding
loss bound. This exhausts the ten-unit profiles at sixteen.
