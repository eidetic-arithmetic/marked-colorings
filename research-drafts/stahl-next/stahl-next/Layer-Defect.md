# One additional loss on the nine-by-three split

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Take $U,T$ of sizes nine and three with arbitrary marks of total
weight $W$ on $U$ alone. A site on the $(4,1)$ layer is written
$A+i$, with $A$ a four-set of $U$ and $i\in T$.

**Theorem.** Suppose $W+2$ colors lose exactly 91 incidences on
this layer against $1+e(S)$. Then their restriction is a copy of
an optimal [marked nine-point coloring](Nine-Inverse.md#equality-for-arbitrary-marks)
with just **one membership removed**. Even after adding one
arbitrary intersecting color, the combined loss on the $(4,1)$
and $(3,2)$ layers is at least 90.

Together with the [case of 90](Odd-Split.md#allowing-an-arbitrary-extra-color)
this would force each color in a strict improvement on 90 to
appear at least three times on every such $(4,1)$ layer.

## The three sums

Let $d(A,i)$ be the loss matrix on the layer. Identify $T$ with
the residues modulo three. For any proper coloring $f$ of the
disjointness graph on the four-sets of $U$ the three numbers
$$
       \sum_A d(A,f(A)+j)-30,\qquad j=0,1,2
$$
are nonnegative by [pullback](Odd-Split.md#a-random-embedding)
and sum to one. Denote the index of the unique one by $j(f)$.

A switch at $A$ changes $f(A)$ from $a$ to $b$ without changing
the other labels and preserves propriety. Such a switch exists
at every $A$, by the [two-point construction](Odd-Split.md#every-equality-solution-factors).
Under a switch, the triple of sums changes by the difference
between two cyclic rotations of the row of $A$. Hence in a
nonconstant row, two entries coincide and the third differs
by one. Call the row positive or negative according as this
exceptional entry is higher or lower, and denote its column by
$i(A)$. Comparison of the three sums before and after a switch gives
$$
        j(f)=i(A)-a \quad\text{in a positive row},\qquad
        j(f)=i(A)-b \quad\text{in a negative row}.
$$
In particular, for two switches possible from the same $f$
at nonconstant rows, the two exceptional columns coincide,
and so do the two subtracted labels. Indeed the same comparison
holds after any relabeling of $f$, in particular after negating
its labels. This argument only requires that each switch
separately be legal.

## At most one nonconstant row

Suppose $A,C$ are two distinct nonconstant rows.

* If they have two common points, use the two-point construction
  on those points. Both rows can switch independently between
  the first two labels. Prescribe their starting labels so that
  the two subtracted labels are different, a contradiction.
* If they meet in at most one point, partition $U$ into two
  four-sets $P,Q$ and a spare point, with $P$ disjoint from $C$
  and $Q$ disjoint from $A$. Use their common point as spare
  if there is one. Give the first label to sets with at least
  three points in $P$ and the second to those with at least three
  in $Q$. For each complementary pair of sets of type $(2,2)$
  on $P,Q$ give one the first label and the other the second.
  Each meets every majority set of either kind, and distinct
  pairs have no disjoint representatives. Give all remaining
  sets the third label since they contain the spare point.
  The neighbors of $A$ all have the second
  label, and those of $C$ all have the first. Both $A,C$ can
  therefore switch to the third label. Since their starting
  labels differ, **both must be negative**.
* In the case of one common point $x$, give its star the first
  label. The remaining graph is a matching, so color it with
  the other two labels, giving all neighbors of $A$ the second
  and all neighbors of $C$ the third. This is possible since
  the two lists are disjoint and each is independent. Now the
  two negative rows have different switch destinations, again
  impossible.

Consequently the only possibility for multiple nonconstant rows
is two disjoint negative rows with the same exceptional column.
Take any proper coloring and translate its labels so first $A$,
then $C$, takes that column. These two pullbacks have equal loss,
and the third has one more. Thus the first two are optimal.
Their loss patterns differ by exchanging just the two disjoint
four-sets.

Such an exchange is impossible for the [classified optima](Nine-Inverse.md#the-classification).
In the centered case the miss degrees of points are $0,20,12$
at the center, leaves and other points respectively. In the
triangle case they are 10 at each triangle point and multiples
of three elsewhere. An exchange of disjoint sites changes eight
degrees by one each. Two centered patterns have only even degrees.
Between the two types a triangle point has degrees differing by
at least two. For two triangles at least three points are outside
both and cannot change degree by one. This excludes the exchange.

There is at least one nonconstant row since $91$ is not divisible
by three. The unique one must be positive by the same congruence.

## Recovering the memberships

Write $E,j$ for the exceptional row and column. Every proper
coloring avoiding $f(E)=j$ pulls back to equality. At any row
$A\ne E$, switch between $j$ and either other label while
preserving this avoidance. In the two-point construction put
the first point in $A\setminus E$, the second anywhere else in
$A$, and use $j$ as first label. Thus $E$ avoids $j$ throughout.
At $E$ switch between the other two labels. Each color in an
equality pullback has size 45, 51 or 56, so none can change by
one. Hence all memberships are constant along each row apart
from the single position $E+j$.

The memberships at that position can only be a subset of the
constant ones. Indeed every color in an equality pullback is
maximal. If a color is absent at $E$, it has a member disjoint
from $E$ whose three copies all occur, forbidding that color at
$E+j$. Each equality pullback meets at most the demand at each
site. Thus the one additional loss at $E+j$ means exactly one
membership was removed.

## The matching tolerates one missing witness

Use the [matching argument on two layers](Odd-Split.md#allowing-an-arbitrary-extra-color).
For every matched blocked triple $R$ on $U$, we need the same
witnesses disjoint from $R$ as before, avoiding the one deleted
membership. For any star centered outside $R$ there are ten
possible witnesses. In the centered case of the underlying pair,
the matched triple uses one leaf and two ordinary points.
For the larger family take the center, the two remaining leaves
and any one remaining ordinary point. For the smaller take the
three remaining ordinary points and any remaining special point.

In the triangle case let $V$ be the six ordinary points.
The blocked triple uses one triangle point and an ordinary pair
$P$. The larger family has six witnesses using both remaining
triangle points. For the smaller family there is the bare
witness $V\setminus P$, and further witnesses whenever a chosen
ordinary triple lies inside it. It suffices to match the ten
chosen triples to distinct pairs inside them, avoiding one
specified pair $V\setminus E$ if $E\subset V$ and $E$ is the
only witness at that pair.

For at most nine chosen triples, the
[shadow sizes](Nine-Inverse.md#a-distinct-obstruction-for-every-miss)
give at least one more pair than triples. For all ten, a shadow
of size exactly ten must be the complete graph on five points.
Indeed if it uses all six points, delete a vertex of minimum
degree $h\in\{1,2,3\}$. This destroys at most $\binom h2$
triangles. The remaining five points have at least one missing
edge and therefore at most seven triangles, at most five if
there are two missing edges. In each case the total is less
than ten. Hence the only tight case has all ten triples of five
points chosen. Now every four-set of $V$ contains a chosen
triple, so no pair needs to be avoided. Hall's theorem gives
the required matching in every case.

Match the 90 losses of the copied optimum as before. Every repair
by the extra color still forces a distinct loss on the neighboring
layer, which proves the theorem.
