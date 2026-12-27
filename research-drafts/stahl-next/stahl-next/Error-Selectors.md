# A deficit at distance at least the first three-unit distance minus 29

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Error counts](Residual-Entropy.md#a-matched-cube-and-its-possible-errors) ·
[Face tests](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances),
the first thresholds satisfy
$$
                              q+r\le n+29 .
$$
In particular some negative excess occurs at distance at least
$r-29$. We refine [the face method](Residual-Flags.md) using
the special structure of a cube with no correct vertex.

Suppose $m=n-q$, $h=r-m\ge30$. Then $q\ge 2r-1$ by the
two-threshold bound and $r\ge31$. Use the matched $q$-cube,
the [band $b\le p\le q-b$](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
for $b=\max(2,m)$, and the
[error sets and readings](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
$T(x),H(x)$. Call a corner clean if $T(x)=\varnothing$.
Each list error marks its direction. An error outside the lists
is called static. We recall that $|T|\le2$, with disjoint sets
of possible $H$ at one and two errors. A pair of errors always
lies on two different moving lists in distinct directions,
and consists of two surpluses or two omissions.

Any band face $F$ of dimension at most 29 and its opposite $-F$
have strictly positive excess between **every** two corners on
opposite sides. Indeed their distance is at least $q-29>n-r$.
In particular a common $(H,T)$ is impossible. Also at two corners
with equal $H$ and one error each, **each marked direction has
the same bit on both sides**. Otherwise the corresponding
error cancels one change and the other error can add at most
one, contradicting strict positivity.

## Two errors are impossible

At a vertex $x$ with two errors take any unmarked step to a
band neighbor $y$. Such a step exists even at the edge of the
band: take steps staying towards the middle, with at least
$q/2$ available directions. At $x$ the offset is outside
$\{0,1\}$, so $y$ must mark this step. Otherwise the two correct
moving lists already use $s$ gains and $s$ losses, contrary
to a capacity.

Suppose first that the two old errors both disappear. Away
from the moving direction this costs two changes, while the
new mark saves only one on the moving lists. If $y$ has
one error, $H$ must also change. If $y$ has two errors, a
further new error costs one away from the moving direction.
Both possibilities exceed the edge bound. Thus one error
persists and $y$ has two errors. Because one persists, the
two errors have the same orientation at the two ends: its
point did not move. Therefore both offsets are at least two
or both at most minus one, by the
[two-error count](Residual-Entropy.md#a-matched-cube-and-its-possible-errors).
This bounds both gains and losses on the edge by $s-1$,
using the capacities at its two ends. But the moving lists
alone cost $2s-1$, impossible.

## Small supports on opposite faces

We first specify what two opposite faces of the 29-skeleton
would have to exhibit. At the center of each band face use
the following vector with 29 coordinates, extending linearly
on the barycentric subdivision. Off the band keep the first
coordinate and extend the others arbitrarily.

* The first coordinate is the mean rank $p$.
* Give each possible $H$ a distinct real number $v_H$. For
  $j=0,\ldots,9$ use the sum of $v_H^j$ over the distinct $H$
  at clean vertices of the face, taking the zeroth power as one.
* For each of the six possible $H$ at a one-error vertex use
  three coordinates. Let $A_H$ be the set of names occurring as
  errors at vertices with this $H$. Use the indicators
  $[|A_H|\ge1],[|A_H|\ge2]$, and the real index of its unique
  name when $|A_H|=1$, with zero otherwise. Use distinct real
  indices for all the names.

As in [the odd map](Residual-Flags.md#the-odd-map), Borsuk–Ulam
gives nested faces with positive weights summing to one, whose
vectors have the same weighted average as those on the opposite
chain with the same weights. Indeed use a unit vector of
polynomial coefficients through degree 29, evaluate at $q$
distinct real numbers, divide by the thirtieth smallest
absolute evaluation and clip to $[-1,1]$. This maps $S^{29}$
oddly into the skeleton. Equality of mean ranks puts every
corner in the chain within 29 of $q/2\ge r-1/2$ in rank, hence
in the band by integrality. Denote the largest face by $F$.

The clean readings on $F$ have Hamming diameter at most two
since all cube distances within $F$ are below $r$ and clean
lists already spend $2s$ per exchange. There are at most five
such readings. To see this, translate a nonempty family by
one member. Its pairs are intersecting, and every singleton
belongs to every pair. With no pairs, one pair or at least
two pairs this gives at most five in total: two or more pairs
form a star or a triangle. Thus the moments for $j=0,\ldots,9$
compare measures supported on at most ten numbers altogether
in the two chains. By Vandermonde inversion they agree.
A common clean reading on opposite sides is impossible, so
**neither side has a clean vertex**.

Each threshold indicator in the last group is monotone along
its chain. Equality of weighted averages forces equality at
each position since every weight is positive. The positions
at which $A_H$ has size one are therefore the same on both
sides. If nonempty, its unique name is constant through these
positions by nesting, and the last coordinate for $H$ forces
the same name on both sides, impossible. Thus every $H$
occurring in $F$ occurs in $-F$ as well and **each side uses
at least two different erroneous names at this $H$**.

## The partition into subcubes

On $F$ every vertex has just one error. Partition the vertices
according to their erroneous name and, for a marked error,
the bit in its marked direction. At an edge changing classes
the moving direction must be marked at one end. Indeed if
neither marks the direction, all $2s$ moving changes are used,
and two different errors off that direction are impossible.

Take vertices $x,y$ such that neither marks a direction in
which they differ. They belong to the same class. Along a
geodesic from $x$ to $y$, the current mark, if any, always
belongs to the initial mark or to a direction already used.
Hence **every** class change must mark the newly traversed
direction at the arriving end. Any class change at all would
give a mark of $y$ among the moving directions.

Each class is a subcube. In fact take the smallest coordinate
subcube containing a class, obtained by fixing its constant
bits. Any two such subcubes for different classes are disjoint.
Otherwise one could choose $x$ in the first class and $y$
in the second agreeing on both marked directions. For example
the first class fixes its marked bit, so the second must
realize that bit somewhere, and conversely. Static errors
impose no bit. This contradicts the geodesic test. Since the
classes already cover $F$, each coincides with its subcube.

At fixed $H$, the opposite face must match all the marks at
this $H$. Thus the marked classes there on the first face have
distinct directions: two different bits on the same direction
could not both be matched, and with the same bit the geodesic
test identifies the class. Also there is at most one static
class on each face by that test. Consequently at each $H$ the
opposite side forces at least one fixed bit on all vertices
with this $H$, and at least two fixed bits unless a static
error can occur at this $H$. Static errors permit only
$\varnothing$ and $\{P_0,Q_0\}$ by the
[error table and its proof](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).

## Excluding a class of codimension zero or one

On each class $H$ changes in at most one position per edge
because the erroneous name stays the same. The six readings
form two components under such changes:
$$
 \varnothing,\{L\},\{R\};\qquad
 \{P_0,Q_0\},\{L,P_0,Q_0\},\{R,P_0,Q_0\}.
$$
Each class uses at most two readings, including at most one
that permits a static error. Indeed for a list error the bit
in its marked direction is fixed, determining whether its
list lies on the selected or the unselected side. On the
selected side the only readings are
$\varnothing,\{P_0,Q_0\},\{R\},\{R,P_0,Q_0\}$, and on the
other side replace $R$ by $L$. Use connectedness of the
class subcube and the two components above.

Suppose a class occupies the entire face or one of its halves.
For any $H$ used there a constraint imposed by the opposite side
cannot be on the direction fixed by the half. Otherwise every
vertex of $F$ at that $H$ would be in this class, violating the
two-name requirement. Thus all forced bits are free within
the class. Its two possible readings cover at most
$1/2+1/4$ of that class by the fixed-bit counts. This is
impossible.

## The last incidence count

At each vertex at least two edges leave its class, by the
codimension bound. Each such edge must be marked at an end,
and each vertex can mark at most one edge. Equality follows.
There are no static errors, and no edge is marked at both ends.

Hence $H$ changes in at most one position on **every** edge.
Indeed a class change uses a single mark, saving one change
on a moving list but costing another to change the error away
from that list. Consequently $F$ uses at most three readings
by connectedness. Each reading requires at least two fixed
bits by the opposite-face test, since the same incidence
count excludes static errors there too. These readings cover
at most $3/4$ of $F$, the final contradiction.
