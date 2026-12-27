# A triple mark and the remaining units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) of the
last rank-five residue, if a mark has weight three, **every
other mark is a unit**. The following table gives necessary
conditions, using the [exclusion at 31](thirtyone.md#result). The numbers $k,f$ count assignments of
Hilton–Milner classes and then classes with four common points
in their exceptions, as in [the charge proof](paid-centers.md#assigning-classes-to-marks).
Each assigned class uses one weight unit at its center.

| Weights | Possible orders | Assignments |
|---|---|---|
| $3,1^4$ | 18–26 | $k=f=0$ |
| $3,1^5$ | 17–30 | $k=0,\ f\ge3$ or $k=1,\ f\le1,\ n\ge20-f$ |
| $3,1^6$ | 18–30 | $1\le k\le2,\ k+f\ge5$ |

[Moving centers among seven marks](seven-centers.md#result)
further forces $k=1$ in the last row, and
[three simultaneous repairs](seven-three.md#result) exclude
that row altogether. At mass eight
[a unit Hilton–Milner center](six-traces.md#result) can always
be obtained at the same weights. Thus we may impose $k=1$ in
that row, leaving **19–30** with $f=1$ necessary at 19.

In particular the sufficient test at order sixteen is now
$\chi_{11}(KG(16,5))=40$. Complete the weights to two with
stars. The upper limit 26 in the first row uses the
[ordering argument for five marks](rainbow-greedy.md#result).
All other new comparisons are independent of that argument.

## Assignment ranges

By [the mass bound](triple-mass.md#result) there are at least
five marks, the total weight $W$ is seven, eight or nine and
the support has size at most $W-2$. Fix a triple mark $x$.
Keep the [classification and charges](paid-centers.md#charges-on-any-smaller-ground)
of the original maximal nonstars, writing $j,d,a,u$ in that
order. We have
$$
                  j+d+a+u=n-9+W,\qquad U=u-k,\quad V=a-f .
$$
Here $U,V$ are the unassigned counts. No assignment occurs at
$x$. Indeed a Hilton–Milner center needs five other marks of
at least its own weight, and a center with a common four-set
of exceptions needs two, by [repair](repair.md#exceptions-through-a-common-trace).

All assigned centers are units except possibly at $W=9$
with two other doubles. In that case the support is five,
$k=0$ and $f\le4$, since
[unit centers are excluded there](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
More generally $k=f=0$ at support five for $W=7,8$.
At support six, $k\le1$ by [the two-center theorem](two-hm.md#theorem).
If $k=1$ then $f\le1$ by [moving the center](moving-hm.md#theorem).
In case $k=f=1$ there is then no further Hilton–Milner class at
the marked center, by the [duplicate argument](paid-centers.md#assigning-classes-to-marks).
At support seven, [the triangle of omissions](triangle-omissions.md#seven-positive-points)
gives $k\le2$.

Thus we can loop over $k=0,\ldots,W-7$, $0\le f\le W-3-k$,
with $f=0$ at $W=7$, and $f\le1$ at $W=8,k=1$. For $W=9$
the replay allows the full range for $f$ and proves that
$k\ge1,\ k+f\ge5$, which forces support seven. The conditions
at $W=8$ in the table force support six. This explains the
conclusion about units.

### Two centers at support seven

When $k=2$ both Hilton–Milner centers use the **same block**
of six marks. Indeed if their blocks differed each would omit
the other center by [equal-weight exchange](thin-three.md#six-point-blocks-of-unit-centers).
Thus both exceptions would be the same five-set. Exchange
one unit of that five-set for the first center. The entire
palette must stay the same, yet the class at the second center
cannot serve the new site. This applies to any choice of two
classes, fixing the block for all of them.

At most one unassigned Hilton–Milner class can now be at either
of these marked centers in total. Otherwise deleting the two
points with four such classes would lose no exceptions,
contrary to minimality of the order. In particular if choosing
$i<U$ unassigned Hilton–Milner classes **we can avoid both
centers**, even when the one extra class exists.

## Charging four remaining classes

Use the [additional charges](triple-mass.md#two-further-charges-under-restriction).
Let $c$ count the small classes with two exceptions at some
point, $\ell$ the long classes among $a$, and $p$ the number
of extra charge units among $d$. Write $r=j-c$. Apply the
[local comparison](triple-mass.md#using-the-two-charges-together)
unchanged at $r\le3$.

At $r=4$ replace all but these four classes by stars, counting
$$
      s=u+2(a+d+c)-2\ell+p-3h,\qquad q=\ell+h
$$
individual losses and four-sets respectively, with
$0\le h\le\lfloor p/2\rfloor$. Indeed for $h$ of the
two-unit classes we can cover all exceptions by a four-set
and one outlier. Use this for every list of at least five.
Other two-unit classes cost four individual sites and a
one-unit class costs three. Enlarging $p$ can only help a
saving by increasing $s$ for each old $h$.

Sort the center counts minus weights, with sum $n-13$.
If $s+7q<85$, on any ten points some complementary pair
is intact, so the first ten entries sum to at least $-2$.
Thus at least eleven entries are nonpositive. If there are
exactly eleven then they sum to at most $-2$, and four
classes with two remaining weight units need
[85 losses](losses-eleven.md#theorem). If exactly twelve,
there is at least one remaining weight unit and we apply
[the first row of the mixed table](mixed-lists.md#theorem).
In all these tests trim remaining marks when needed.
If at least thirteen, use ordinary demand on thirteen.
By [the cycle bound](cycle-cover.md#theorem) we need
$$
                    s+3q\ge27+\mathbf1_{q>0}.
$$
These are the alternatives in `possible`.

## Repeated centers and companions

Delete $i\le U$ and $t\le V$ unassigned classes together with
their centers, padding by ordinary points to leave $m=n-i-t\ge12$
points. Remove assignments at the deleted centers. Write $h,y$
for their two counts, reusing $h$ locally.

* The $i$ selections can bring at most $b=1$ Hilton–Milner
  companion, with $b=0$ if $k=0$, if $i=0$, if $k=2$ and
  $i<U$, or if $W=8,k=f=1$.
* Except for the possible doubles, the $t$ selections bring
  at most $t$ more companions of either type. Thus
  $y+\max(0,h-b)\le t$. The possible doubles occur only
  with $W=9,k=0,f\le4$. There use $\min(f,2t)$ four-point
  companions, allowing extra assignments to be consumed
  even at retained points.
* At $W=9$ each surviving assigned Hilton–Milner class
  loses at least $v=h+\max(0,y-1)$ points of its exception
  since the block omits at most one mark. If $v>0$ this
  adds $\binom{m-6+v}4-\binom{m-6}4+1$ to its charge.

For $W=8,k=0,f=2$ we make one further test. If two of the
$V$ classes have the same center, for any $2\le t\le V$ we
may select them both. We can now keep **one more point**
at $m=n-i-t+1\ge12$. Consume all $f$ assignments. In the
[charge inequality](paid-centers.md#removing-the-unassigned-classes)
subtract $A_m$ from the available budget, allowing
$i+(m-4)(t+f)$ losses. Indeed there is one fewer class than
for the usual saving at this order. If any such comparison
fails, all $V$ centers are distinct. Then at most $f$ of
these centers are marked. Taking ordinary centers first
limits the additional companions to $\max(0,t-V+f)$.
This alternative is `simple` in the checker.

The remaining numerical steps are those of
[the last charge test](triple-mass.md#the-last-charge-test-at-mass-ten).
The original size of a small two-exception class gives the
additional charge $K_n-T_1(n)$ at $18\le n\le21$ and
$K_n-T_2(n)$ from 22, since the count at overlap $v$ of two
exceptions is exactly $T_v(n)$ by maximality. There are no
such small classes before 18. At every deletion use the
full first row of the mixed table at twelve. Use the least
bounds so far on $\ell+p$ and $p$ also in the local test
for four remaining classes.

## The last case on sixteen points

Only $(W,j,d,a,u,k,f)=(8,5,2,8,0,0,5)$ remains. All ten
large classes have two exceptions each. The size slack at
sixteen is ten, so the five small classes all have size at
least $936-10=926$.

### A family with at least 926 members

For any maximal intersecting nonstar on sixteen points of
size at least 926, either it is a triangle, or at some center
it has at most three exceptions or its exceptions have a
common triple.

Indeed the [bound without a transversal pair](five.md#normalization-and-capacities)
is $T_0(16)=879$. Choose a transversal pair and take its
endpoint of greater or equal degree as center. Let $g$ count
the exceptions. The members containing the other endpoint
alone are the exceptions. There are at least $g$ members
containing the center alone. Every member through both
endpoints is present.

With $K(g,10,4)$ denoting the Kruskal–Katona shadow bound,
the forbidden four-sets at the center thus satisfy
$$
                    K(g,10,4)\le\min(439+g,\tbinom{14}4-g).
$$
Indeed the charge is at most $1365-926=439$, and the
forbidden four-sets avoid the other endpoint. This leaves
$1$–$21$, $56$–$66$ and $276$–$286$ for $g$.
Use the [prefix test](thirteen.md#small-exception-lists) for
$4\le g\le15$, and the [two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
for the other lengths from sixteen up, with fifteen points
off the center and the [same slopes as at fourteen](wide_fourteen.py).
These force a common triple through $g=66$ and a common
pair in the last interval. In that interval any member
through the center avoiding the pair would leave at most
$\binom{13}3-\binom93<276$ exceptions. Thus every member
contains two of the center and the pair, giving a triangle.

### Taking the last step to twelve

Remove all eight classes counted in $a$. They pay for all five
unit marks and leave three unassigned classes. Delete the
centers of these three. We may keep their paid companions'
other centers as ordinary points, since the only remaining
mark is the triple at $x$. The losses cost at most sixteen
individual sites.

If either class counted in $d$ has center different from $x$,
delete that center and class as well. Pad by ordinary points
to twelve. There are at most eighteen losses, impossible.
The same argument works for any of the five small classes
with a center as above different from $x$, since sixteen
sites beside a pair or a triple are allowed by
[the mixed table](mixed-lists.md#theorem). A triangle always
offers such a center, with all exceptions containing a pair.

Thus we can take both $d$ classes and two small classes at
$x$. Delete $x$ with these four classes and pad to twelve.
The four classes pay for the three units and the point.
There are at most twenty individual losses besides the two
small lists. If both lists have common triples the allowance
is 23, with just one triple it is 33 and with none it is 41.
A list without the triple costs only three more sites.
This finishes the contradiction.

## Replay

Run `leancap-run python3 -B triple_units.py`. The
[checker](triple_units.py) starts with the original size
and local filters in [the profile enumeration](paid-centers.md#replay),
using $U<n-12$ as before. It tests only assignments outside
the result's necessary conditions, with the support and order
consequences applied afterwards. For masses seven, eight and
nine the comparisons cover 442, 20014 and 29099 assignment
profiles respectively. The prefix test at sixteen visits
216 nodes. The calculation uses the separately checked
[matching](mixed-lists.md#choosing-a-pool) and
[cycle](cycle-cover.md#covering-all-completions) bounds.
