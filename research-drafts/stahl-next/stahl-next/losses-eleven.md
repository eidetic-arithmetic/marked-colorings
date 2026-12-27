# A loss bound at eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The [sharp marked result](Eleven-Sharp.md#theorem) gives 100.
See also the [sharp two-color bound](Opposite-Shifts.md#theorem)
and the [reduction for arbitrary weights](Eleven-Structure.md#reduction).

## Theorem

On eleven points give each five-set $A$ demand $1+e(A)$ for
nonnegative integer weights of sum $W$. With $W+2$ intersecting
families **at least 85 incidences are missing**, counting a
shortfall of $b$ at one set as $b$ losses. With the same weights
100 losses suffice, by using all prescribed stars and two
majorities on disjoint five-sets. Each majority has size 181
and they are disjoint.

Here is a proof of the lower bound. The numerical comparisons
in [the checker](losses_eleven.py) run with
`python3 -B losses_eleven.py`.

## A class close to a triangle

Let $F$ have size $189\le f\le196$ and diversity
$g\ge42-2(f-189)$. The following table bounds the number of
members meeting some fixed triple in fewer than two points.

| $f$ | 189 | 190 | 191 | 192 | 193 | 194 | 195 | 196 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Outliers | 9 | 8 | 7 | 4 | 1 | 0 | 0 | 0 |

Take a maximum-degree point $x$. Its degree is $M=f-g$. On
the ten other points the $g$ exceptions use at most one of each
complementary pair, so $g\le126$. Write $K(a,k,b)$ for the
Kruskal–Katona lower bound on the $b$-shadow of $a$ sets of size
$k$. The complementary five-sets of the exceptions forbid at
least $K(g,5,4)$ choices in the link of $x$. This is at most
$D=210-M$, leaving $g\ge43$ in the given range.

We seek a pair $y,z$ occurring in at least $r$ exceptions. For
$g<52$ use the [two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
on ten points with complementary rank five, charge $210-f$ and
[the same slopes](wide_fourteen.py). Two points each have
exception degree at least $g-1$, giving $r=g-2$.

For $g\ge52$ first force two high degrees in the whole family.
Every degree is at least $p=f-126$ by complementary pairs.
With $\mu=5f/11$ the [variance argument](thirteen.md#excluding-high-diversity)
gives
$$
  63(9f^2/462-3f)\le\sum_i(d_i-\mu)^2
     \le 11(M-\mu)(\mu-p).
$$
Indeed the first two Kneser eigenvalues are $6,-5$, the others
at least $-3$, and the point incidence Gram matrix is
$126I+84J$. If $x$ and at most one other point have degree above
90, the upper bound can be replaced by
$$
      11(90-\mu)(\mu-p)+2(M-90)(M-p)
$$
by summing $(d_i-90)(d_i-p)$. This is too small in every case
left by the first comparison, all of which have $M\ge90$.

Take the two further points of degree at least 91. If one
occurs in $d$ exceptions, its whole degree lies between
$$
  84-D+\max\{K(d,5,4),g-d\}+d
   \quad\text{and}\quad 84-K(g-d,4,3)+d.
$$
Of the $D$ missing members at $x$, the maximum term bounds
from below the number avoiding this point, and $K(g-d,4,3)$
bounds from below the number using it. Enumerate both exception
degrees with these intervals meeting $[91,M]$. For their common
count $r$ keep just values passing the two-point shadow bound
`two_point_shadow` with rank five and limit $D$.

In either range at most $g-r$ exceptions fail the triangle
condition for $x,y,z$. If $u$ members through $x$ miss both
$y,z$, their complementary four-sets on the other eight points
forbid at least $K(u,4,3)$ triples extending $y,z$ off $x$.
Thus $K(u,4,3)\le56-r$. Taking the largest possible $g-r+u$
gives the table.

## Replacing small diversities

Suppose the loss is at most 84. Write $L=210-|F|$ for each class,
so $\sum L\le84-42=42$. As in the
[earlier bound](large-thirteen.md#at-least-five-classes-of-size-at-most-405),
diversity $g\ge8$ costs at least 14, by shadows for $8\le g<21$
and the diversity theorem at $u=3$ for $g\ge21$. For $g<8$,
shadows give $3g\le2L$.

Keep the $j\le3$ classes of diversity at least eight. Replace
the others by full stars at maximum-degree points, losing at
most $R$ further incidences where $R$ is the sum of their
diversities. We have $R\le28$. Write $a_i$ for the signed
number of stars at point $i$ minus its weight. Thus
$\sum a_i=2-j$. On the ten smallest entries some complementary
pair has no loss, since $84+28<126$. Its total demand requires
the sum of these entries to be at least $2-j$. So the largest
entry is nonpositive and $j\ge2$.

If $j=3$, all three charges equal 14 and the other classes have
charge zero, hence are full stars. If one of the three has
diversity at most eleven, replace it too, taking that diversity
as $R$. The same complementary-pair comparison applies.

## Two remaining classes

Now all $a_i=0$. In both ways of reaching two classes, $R\le14$
and the removed charges sum to at least $R$. The larger remaining
class has size $f$ with $189+R/2\le f\le196$. Its diversity is
at least $42-R$ because off any center the other class has at
most 126 members and at most $84+R$ of the 252 sets can be
missed. Apply the table.

Outside the triangle there are 266 sites. The other class can
cover at most 161 of them. Allow all 56 sites on the other
eight points. For each complementary pair of four-sets on those
eight points, extending by one of the three triangle vertices
gives six sites, at most three in an intersecting family. Indeed
match the two triples of extensions by a cyclic shift to get
three disjointness edges. This gives $56+35\cdot3=161$.
If the table entry is $b$, the loss is therefore at least
$105-b>84+R$ since $b+2(f-189)<21$ in every column.

## Equality in the three charges

There remain three classes of size 196 with diversity at least
twelve. All the $a_i$ vanish except $a_v=-1$ at a single point.
Since $\sum L=42$, no site can receive more than its demand.
The three classes must be pairwise disjoint off $v$ and have
no common site through $v$.

At diversity at least 28 the table gives a full triangle.
From twelve through 27 the shadow test allows only $g=21$.
The two-point test `force_points` with charge 14 forces three
points in every exception. Hence the exceptions are all 21
extensions of a triple $T$ off $x$. The members through $x$
are exactly those meeting $T$, by intersection and size.

Except in this latter case with $x=v$, each class contains all
five-sets off $v$ through some pair avoiding $v$. In the latter
case it contains all sites off $v$ through a triple. A pair
and either a pair or a triple fit in one five-set off $v$.
Thus all three classes must have $x=v$. But $v$ and one point
of each triple fit in a common five-set through $v$, again
impossible.
