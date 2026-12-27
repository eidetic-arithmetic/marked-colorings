# All equality pairs at nine points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The classification

Let two intersecting families of four-sets on nine points cover
96 sites. The families are disjoint as lists of sites, have sizes
51 and 45 and are both maximal. Write $F$ for the larger family
and $G$ for the smaller one. Exactly the following forms occur.

* **Triangle.** Fix a triple $T$ and let $U$ be the other six
  points. Take for $F$ all sites using at least two points of $T$.
  On $U$ choose one triple of each complementary pair, independently.
  Take for $G$ all sites in $U$ together with every extension of a
  chosen triple by a point of $T$.
* **Center and three leaves.** Fix a point $b$ and a triple $T$
  away from it. Let $U$ be the other five points. Take for $F$
  every site containing $T$ or containing $b$ and at least one
  point of $T$. Take for $G$ all sites meeting $U$ at least three
  times.

In both cases every miss has exactly six disjoint triples that
cannot be extended in either color upon adding a point. The
triples can even be chosen [simultaneously without repetition](#a-distinct-obstruction-for-every-miss).

## Starting with the shifted pair

Apply [opposite shifts and completion](Opposite-Shifts.md#opposite-shifts)
at rank four. On eight points there are 72 completed ideals.
Run `python3 -B nine_inverse.py`. The [checker](nine_inverse.py)
uses the same ideal recursion and projection as the two-color
calculation at rank five. Among the $72^2$ ordered pairs of
oppositely lifted ideals, every union of size at least 96
comes from two disjoint families of sizes 51 and 45. With
the larger one shifted toward the beginning, six pairs have the
triangle on the first three points and one has the first point
as center and the next three as leaves.

Thus neither completion nor shifting can have increased the union
of the starting pair. The sum of the two sizes is unchanged by
shifting and cannot decrease on completion. Since it started at
least 96 and ended at 96 there was no overlap at the start and
no enlargement on completion. The family sizes are unchanged.
Enlarging either original family would contradict the same bound
on the completed size sum, so both are maximal.

## Reversing a shift in the larger family

For the exchanged points $x,y$ list the triples $A$ off them
with exactly one of $A+x,A+y$ present in $F$. Their list is
unchanged by the shift. Before the shift, two disjoint listed
triples had to use the same index. It therefore suffices to
show the graph on the list joining disjoint triples is connected
whenever the list is nonempty. Then the preimage is either the
same family or the family obtained by transposing $x,y$.

For a triangle the only nonempty list exchanges a triangle
point and an outside point. Each listed triple takes one of the
two remaining triangle points and two of the five remaining
outside points. The same list occurs for the centered family
when exchanging the center with a leaf. This graph is connected.
On the pairs of five points disjointness gives a connected graph,
since two distinct intersecting pairs have a common disjoint
pair. It has an odd cycle, for example the cyclic translates of
$\{0,1\}$ in steps of two modulo five. Thus a connecting walk
can have either parity. Alternate the chosen triangle point or
leaf along the walk.

Two more exchanges have nonempty lists for the centered family.

* A leaf and an outside point leave four outside points. One type
  of triple consists of the center and a pair of those four.
  The other consists of the two remaining leaves and one of the
  four. The graph joins a pair to each point outside it. Any two
  points have a common neighboring pair, and every pair has a
  neighbor.
* Exchanging the center with an outside point gives triples with
  one or two leaves and the rest from the remaining four outside
  points. For each leaf, group the triples with that single leaf
  and the triples using the other two leaves. Each group is
  connected by the same pair-point argument. Between any two
  groups use two different single leaves and complementary
  outside pairs to get an edge.

Reversing all shifts therefore preserves the form of $F$ up to
permutation.

## Recovering the other family

For a triangle the available sites are the 15 four-sets of $U$
and the extensions of triples of $U$ by one point of $T$.
On a complementary pair of triples the extensions contribute
at most three. If both triples are used, only the same one
index is possible, giving two. Thus size 45 requires all 15
bare sites and exactly one entire side of every complementary
pair.

For the centered family the available sites are the five
four-sets of $U$, the extensions of its triples by one of the
four special points, and the extensions of its pairs by two
leaves. For each ordinary triple group its four extensions with
the three two-leaf extensions of the complementary ordinary
pair. Choosing $r>0$ of the latter excludes the center and $r$
distinct leaves as indices of the former, leaving at most three
sites in that group. Size 45 requires all groups to contribute
four, which determines $G$.

Conversely these constructions are intersecting in each color.
In the triangle case the chosen triples meet because no two
are complementary. In the centered case the prescribed sites
through $b$ meet every site containing $T$, and majority on
five points gives intersection for $G$. The size counts above
give equality.

## A distinct obstruction for every miss

Call a triple blocked if each color contains a member disjoint
from it. Then an extension of that triple by a new point is
unavailable to both colors.

For a triangle every miss is $i+P$ with $i\in T$ and $P$ an
unchosen ordinary triple. Its complement is the two other
triangle points and the chosen ordinary triple $S=U\setminus P$.
A triple there with two triangle points meets all of $F$, and
$S$ meets all of $G$. The six triples using one other triangle
point and two points of $S$ are blocked. For $F$ use the other
two triangle points and for $G$ use the four remaining ordinary
points.

Match the ten chosen triples $S$ to distinct pairs inside them.
Indeed any $r\le10$ triples have at least $r$ pairs in their
lower shadow by Kruskal–Katona.
For a direct check the minimum shadow sizes for $r=1,\ldots,10$
are $3,5,6,6,8,9,9,10,10,10$. Hall's theorem applies.
Combine this matching with a cyclic permutation of the three
triangle indices.

For the centered family every miss consists of two leaves and
a pair $P$ of ordinary points. Its complement contains $b$, the
unused leaf $i$ and the ordinary triple $U\setminus P$. A triple
containing both $b,i$ meets all of $F$, and the ordinary triple
meets all of $G$. The six using one of $b,i$ and two ordinary
points are blocked. To miss $b$ use all the leaves, and to miss
$i$ use the center and another leaf. To miss the ordinary pair
in $G$ use the three remaining ordinary points. Match the ten
ordinary pairs to distinct disjoint pairs by Hall's theorem on
the regular bipartite graph of degree three. Extend each matched
pair by the unused leaf $i$.

Thus the [one-miss obstruction](marked-nine.md#extending-an-equality-pair)
has a simultaneous version. With a fresh point $z$ carrying all
$W$ mark units on ten points, suppose two of the $W+3$ colors
already cover 96 sites off $z$. Then the total loss is at least
**30**, without a size restriction on the other $W+1$ colors.
For each old miss repaired by one of them, that repairing color
cannot use the matched extension through $z$. Neither can the
first two colors. This leaves at most $W$ names for $W+1$
demands at a distinct new position for each repair. Unrepaired
misses cost one each on the old ground.

## Equality for arbitrary marks

Put nonnegative integral weights of mass $W$ on the nine points.
Every solution with $W+2$ colors and loss 30 against $1+e(S)$
consists of the $W$ full stars at the prescribed centers and one
of the [unmarked equality pairs](#the-classification). In particular
no site receives more than its demand.

We use induction on $W$. Any color contained in a star must have
a marked center. Otherwise, off this center, each complementary
pair on eight points needs $W+2$ incidences from $W+1$ colors,
giving at least 35 losses. Enlarge the color to the full star and
remove it along with one mark. The residual solution still has
loss 30 by the [marked theorem](marked-nine.md#theorem), and by
induction never exceeds its demand at a site. Hence each membership
in the removed star was necessary. The color was already full.

Suppose then that $W>0$ and no color lies in a star. Enlarge to
maximal intersecting colors. Each has size at most 53. The total
slack in this bound is at most
$$
  53(W+2)-(96+56W)=10-3W,
$$
so $W\le3$. By the [large-family list](marked-nine.md#zero-or-one-mark-unit)
every maximal nonstar of size above 51 has size 53 and has one
exception to a star.

Suppose $W\ge2$. There cannot be $W+1$ colors of size 53.
Replacing them by stars raises the loss to at most $30+4<35$.
Omit a point where the number of star centers exceeds the number
of marks. Each complementary pair on the remaining eight points
still needs at least two incidences after the stars, and only one
color is left. This rules out $W=3$, when the slack is at most one.
At $W=2$ the sizes must be $53,53,51,51$. Replace the two largest
by stars. Their centers must match the marks with multiplicity,
since a surplus at a point leaves demand at least three per
complementary pair off it, with only two colors left. Hence the
two remaining families cover at least $126-32=94$ sites. The
[shifted pair check](nine_inverse.py) also verifies that any pair
covering at least 94 has size sum at most 100, since shifting and
completion decrease neither the union nor the sizes. Here the
sum is 102.

Finally let $W=1$. Run the [nine-point check](marked_small.cpp)
as in the [replay instructions](marked-ten.md#replay). The function
`check_nine(true)` uses budget 30. The three colors must supply at
least $182-30=152$ useful incidences, so one has size at least 51.
Of the remaining two, one must meet the residual support at least
$\lceil(152-53)/2\rceil=50$ times. The same lists therefore suffice
as for [budget 29](marked-nine.md#zero-or-one-mark-unit). In each
of the 12 relabeled rows, try all maximal nonstars paying at least
half the remaining requirement, rounded up. The 28,168 last-color
tests exclude even an arbitrary intersecting last color. This
finishes the induction.

## Extension with marks on the old points

On ten points with arbitrary weights, choose $z$ with $m=e_z$
and write $W_0$ for the weight off $z$. Suppose $W_0+2$ of the
$W_0+m+3$ colors have loss 30 on the nine points off $z$. Then
the loss on all ten points is at least **30**.

Indeed, by the classification just proved, the old losses are
the 30 single misses of the underlying unmarked pair. Use the
[distinct blocked triples](#a-distinct-obstruction-for-every-miss).
At an extension $T+z$ at most $e(T)$ of the old stars can
contribute. A star centered outside $T$ has an old member disjoint
from $T$. Neither color of the unmarked pair can contribute.
If the matched old miss was repaired, at least one of the remaining
$m+1$ colors is forbidden at $T+z$ as well. The demand there is
$1+e(T)+m$, so this costs one distinct loss per repair.
