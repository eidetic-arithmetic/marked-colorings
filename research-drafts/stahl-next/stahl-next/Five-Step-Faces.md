# A deficit within five of the first three-unit threshold

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Ten coordinates](Ten-Coordinates.md) ·
[Error counts](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)

## Result

For every saving in the [actual marked setting](Opposite-Slices.md#two-distances),
at every choice of the complementary monotone extension,
$$
                           q+r\le n+5 .
$$
In particular some negative excess occurs at distance at least
$r-5$. We use the whole hypersimplex of internal choices and
compare opposite path cuts on its faces.

Suppose $m=n-q$ and $r-m\ge6$. Then $q\ge2r-1$ and $r\ge7$.
Keep the two endpoints and lists of the
[ten-coordinate proof](Ten-Coordinates.md#result). Its error
bound and [leaf orientations](Ten-Coordinates.md#which-errors-can-occur-at-a-leaf)
hold at all ranks $b\le p\le q-b$, $b=\max(2,m)$. Indeed
$m<r$ gives the full endpoint lists and the comparisons used
in the [band calculation](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
are unchanged. There are more than two steps towards the middle
for [excluding two errors](Error-Selectors.md#two-errors-are-impossible).
Every point pool used for the leaf test has at least two choices.

Thus there is at most one erroneous name at a vertex. For
a list error, mark its point. An error elsewhere outside the
four names $L,P_0,R,Q_0$ is called static. At vertices with an
error the readings $H$ of the four names lie on paths zero
and one respectively:
$$
      \{L\},\ \varnothing,\ \{R\}
        \qquad\text{and}\qquad
      \{L,P_0,Q_0\},\ \{P_0,Q_0\},\ \{R,P_0,Q_0\}.
$$
A leaf is an end of one of these paths, a center is its middle.
Errors at leaves are list surpluses on path zero and list
omissions on path one. In fact every list error on path zero
is a surplus, since an omission at its center would give
offset $-2$, impossible by the loss bound on a move avoiding
the marked point.

## A map on the hypersimplex

Use all $q$-sets $C$ of $I\cup J$ as vertices, reading at
$CK$, with antipode $\bar C$ complementing only in $I\cup J$.
The hypersimplex is their convex hull, the section of the
unit cube of dimension $2q$ by coordinate sum $q$.
A positive-dimensional face fixes some bits and varies
$a$ ones on $k$ remaining points, with $0<a<k$. It has
dimension $k-1$ and Johnson diameter $\min(a,k-a)$.
We use the ten-skeleton, so all face diameters are at most
five.

Index the names by distinct positive integers $t$. Use ten
real coordinates at the vertices as follows. Keep the first
coordinate everywhere and set all others to zero off the band.
At a clean vertex use only the first two groups below, and
at a vertex with an error use only the first and last groups.

1. Use the rank $p$.
2. For a clean vertex take five signs $\pm1$ from the four
   bits of $H$ and their parity.
3. For a vertex with erroneous name $t$ use four coordinates:
   * the indicator of path zero,
   * the indicator of a center,
   * $t$ for a center and zero for a leaf,
   * the following last value. On path zero use $3t+u$ where
     $u=-1,0,1$ in path order. On path one use $t^2$ if this
     vertex is a center and its antipode also has an error on
     path one, and zero otherwise.

Extend by assigning to each face center the average of its
vertex vectors, then linearly over the barycentric subdivision.
Borsuk–Ulam gives a point of this skeleton having the same
value as its antipode. Here is one justification for applying
it. The ten-skeleton is 9-connected by cellular approximation,
since the whole polytope is contractible. Map a pair of opposite
points to antipodes in the skeleton, then extend successively
from each equator over a hemisphere up to dimension ten,
using the antipodal extension on the other hemisphere.
Composing with our vector map gives a map on $S^{10}$.

Let $F,-F$ be the minimal faces containing these points.
We are comparing averages with strictly positive weights at
all their vertices, since the full face centers receive positive
coefficients. Equality of mean ranks puts both means at $q/2$,
so every rank is within five of $q/2\ge r-1/2$. All are in
the band by integrality, also for $m=1$ since $r\ge7$.
We have $E\le2$ within either face and $E\ge1$ across faces:
cross distances are at least $q-5>n-r$.

## No clean vertices

The five signs of two clean vertices in one face have inner
product at least one. Their four readings are at distance at
most two because their lists are correct, and adding parity
still gives distance at most two. Across faces the inner
product is at most one, since equal clean readings are excluded
and the augmented distance is even. Write $a_+,a_-$ for the
clean masses and $v$ for the common weighted sum of the five
signs. If either mass is positive, then
$$
          \|v\|^2>\max(a_+^2,a_-^2),\qquad
          \|v\|^2\le a_+a_- ,
$$
using the within-face bound on the larger side (strict on
the diagonal) and the cross bound. This is impossible.

## Switching paths on a face

If $F$ uses both paths then so does $-F$. An exchange between
paths uses a marked moving point at each end by the
[edge test](Ten-Coordinates.md#central-cube). In fact this
test applies to any exchange: if neither end marks a moving
point, different errors would cost two changes off the moving
lists. If exactly one does, saving one change on the moving
lists costs one extra off them. In either case $H$ changes on
at most one bit.

Consider the graph $J(k,a)$ of $F$. Suppose $k-a\ge2$.
For a change from path zero at $X$ to path one at $Y=X-i+j$,
the mark at $X$ is the absent $j$ by the surplus property.
The mark at $Y$ must be the same $j$. Otherwise it is $i$,
and for another absent $l\ne j$ the vertex $X-i+l$ must
be on both paths since neither step to it uses the mark
at the starting vertex.

All vertices omitting $j$ are now on path zero and marked
at $j$. To check propagation, any step $X\to X-c+l$ keeping
$j$ absent stays on path zero. The vertex $X-c+j$ stays on
path one since it equals $Y$ or is adjacent to $Y$ with
$j$ unchanged. Thus $X-c+l$ is itself at a crossing, marked
at $j$. This propagates throughout the connected layer
omitting $j$, and gives the assertion for all vertices
containing $j$ as well, which are on path one.
For $k=2$ a mixed face is one edge and the same path
description still holds, with the path-zero end marked at $j$.

When $k\ge3$, at least one side has at least two free
omissions, so take this to be $F$. On $-F$ every path-zero
vertex is also marked on a moving point: this follows by
the same argument or because that face is a clique.
Two exact antipodes cannot both lie on path zero. Their
list errors would be distinct surpluses, canceling two
changes while $H$ contributes at most two. Consequently
a path-zero vertex on $-F$ must omit $j$. If that face
has just one free omission there is a single such vertex.
Otherwise the same path description gives all vertices
omitting some $j'$, necessarily $j'=j$ since $j'$ could
otherwise be omitted with $j$ present. The same conclusion
for $k=2$ follows directly by the antipodal test.

Thus every exact pair has one vertex on each path. In
particular the last coordinate vanishes on path one. On
each side the layer on path zero is connected with mark
$j$ fixed, so it has a single erroneous name. This follows
by the edge test for moves keeping $j$ absent. Its possible
readings are the center and at most one leaf, since the
point of the error has fixed membership. Equality of path
masses and the last coordinate forces equal conditional
means of $3t+u$. Hence $t$ agrees on both sides, and the
sign of the common mean of $u$ gives a common leaf if
nonzero and a common center otherwise. Equal readings with
identical errors violate strict positivity across the faces.

## Staying on one path

The two faces now use the same single path. The
[antipodal test for centers](Ten-Coordinates.md#when-one-path-occurs)
applies: two exact antipodes cannot both be leaves, since
their errors would be distinct and would cancel two list
changes. Thus the two equal center masses are positive.
A center with a list error requires its exact antipode
to be a leaf with that very same error, by the same count.
This entails a surplus at the center on path one. Path
zero would require the impossible omission at its center.

All static errors within a face have the same name, just as
on a cube. Along a geodesic starting with a static error,
any change of name requires the arriving vertex to mark
one of the newly exchanged points, since earlier pairs
are disjoint from all later pairs. So a different static
error cannot be reached.

On path zero, equality of mean index at the centers now
gives a common name, a contradiction. On path one at least
one face has a single erroneous name throughout its centers.
This holds for vertices and edges by the
[one-path argument](Ten-Coordinates.md#when-one-path-occurs).
For $k\ge3$ use the face with at least two free omissions.
A center with a marked point would be at offset two.
One can make a move avoiding its mark because that point
is absent. The gain capacity $s-1$ forces an omission on
the arriving list, using all the gains. There can be no
new reading in $H$, so the next vertex must also be a center,
contrary to the required surplus for a marked center.
Thus all centers on this face have static errors.

The last two coordinates on path one now give equal conditional
first and second moments of the center indices. As one side
has zero variance, the other has the identical constant name,
the final contradiction.
