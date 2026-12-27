# Ten coordinates for the first two thresholds

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Single-error test](Error-Selectors.md#two-errors-are-impossible) ·
[Matched choices](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances),
the first distances with excess at least three and four satisfy
$$
                            q+r\le n+10 .
$$
Thus a negative excess occurs at distance at least $r-10$,
uniformly in the order, the weights and the extension.

Assume $h=r-(n-q)\ge11$ and put $m=n-q$. Then $q\ge2r-1$
by the two-threshold bound and $r\ge12$. Use the
[error description](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
and [table](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).
Every rank $b\le p\le q-b$, $b=\max(2,m)$, has at most
one error by the [two-error exclusion](Error-Selectors.md#two-errors-are-impossible).
These statements apply to every internal choice $C$ in the
band, since any given choice is obtained by some matching of
$I$ to $J$. The lists and four remaining names depend only
on the endpoint arrays. The numerical assumptions needed there
hold: the full lists use $m<r$, the comparisons use $b\le p\le q-b$,
and we have more than two available moves towards the middle.

## Central cube

Now pair points **within** $I$ and within $J$, leaving one
mixed pair if $q$ is odd. Take one point of each pair,
retaining $K$ throughout. This $q$-cube has ranks
$\lfloor q/2\rfloor,\lceil q/2\rceil$ only. Recall that
$H$ records the subset present among $L,P_0,R,Q_0$.
A vertex is clean if it has no error. An error on a point
list marks its paired direction. Other errors are static.

We use these observations on a face $F$ of dimension at most
ten and its antipode $-F$ in this cube.

* All distances in $F$ are below $r$, so $E\le2$ there.
  Across $F,-F$ every distance is at least $q-10>n-r$,
  so $E\ge1$. In particular equal $H$ with identical error
  sets on the two sides is impossible.
* At an edge with no clean end, different erroneous names
  require a mark in the moving direction at one end. If
  at most one end marks the direction, $H$ changes on at most
  one bit. Indeed the moving lists save at most one change,
  and with exactly one mark an error outside the moving lists
  costs one further change.
* For one error, the six possible readings $H$ form two paths
  under one-bit steps:
  $$
      \{L\},\ \varnothing,\ \{R\}
        \qquad\text{and}\qquad
      \{L,P_0,Q_0\},\ \{P_0,Q_0\},\ \{R,P_0,Q_0\}.
  $$
  Call these paths zero and one, their middle vertices centers,
  and their ends leaves. Static errors occur only at centers.

### Which errors can occur at a leaf

Every error at a leaf on path zero is a surplus, and every
one at a leaf on path one is an omission. Indeed the offset
at any vertex of the band is $|H|-1$, plus one for a surplus
or minus one for an omission. Offset three is impossible,
since on a step avoiding the erroneous point the arriving
list alone gains at least $s-1$ while the capacity is $s-2$.
This excludes a surplus at a leaf of path one.

Suppose at $H=\{R\}$ there is an omission. The erroneous list
is a selected $B_j$ by the
[table and its orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).
Take a departure of a different point of $J$ and an arrival
from $J$ at the same rank. The loss capacity at offset $-1$
is $s-1$. Thus at least one name from the departing list
remains. This uses the sole error at the next vertex, so all
$s-1$ other names on this list are lost and $R$ stays. But
the new error is on an unselected $B$ list, which precludes
$R$ in the reading by the same table. Interchange $I,J$
and the endpoints for the other leaf.

## The map

Give each name a distinct positive integer $t$. At cube
corners use the following ten real coordinates. The first
six are zero except at clean corners, and the last four
are zero except at corners with an error.

1. At a clean corner use a one followed by the four bits of
   $H$ and their parity bit.
2. Use the indicator of path zero and, on that path only,
   $3t+u$ where $t$ indexes the erroneous name and
   $u=-1,0,1$ in path order. The second coordinate is zero
   off this path.
3. Use the indicator of a center and, at centers only, the
   index $t$ of the erroneous name, with zero elsewhere.

Extend by multilinear interpolation. Borsuk–Ulam gives equal
values at some point of the ten-skeleton and its opposite.
As in [the face proof](Residual-Flags.md#the-odd-map), use
a unit vector of polynomial coefficients through degree ten,
evaluate at $q$ distinct reals, divide by the eleventh smallest
absolute value and clip to $[-1,1]$. Let $F,-F$ be the minimal
faces at the two points. Equality compares weighted averages
at corners, with strictly positive weights on each face.

The clean masses are equal. If positive, condition on clean
corners and use the first six coordinates. The two distributions
of the five-bit words have identical means. Yet every cross
distance of the words is at least two by parity and distinctness
of clean readings across the faces. Every within-side distance
is at most two, since the lists already spend $2s$ per exchange
and parity rounds the remaining cost up to an even number.
This is impossible: for independent draws the expected Hamming
distance depends only on the two means. On one side this
expectation is strictly below two because a word may repeat.
Thus **there are no clean corners on either face**.

## When both paths occur

If $F$ uses both paths then so does $-F$, by equality of
their path masses. Each edge switching paths must be marked
at both ends. Consequently such edges form a matching.
A nonempty matching cut of a cube consists of all edges of
one direction: the opposite edge of every square through
a crossing edge must also cross. Thus each path occupies
one half-face and all marks are in the crossing direction.

Throughout the half-face on path zero, the erroneous name
is constant by the edge observations. Its point has fixed
membership, so only the center and one particular leaf
can occur. Indeed the possible leaf is determined by whether
the erroneous list is selected or unselected. The same holds
on the opposite face. Equality of conditional means of $3t+u$
forces the same $t$ on both sides. Then equality of the two
means of $u$ forces a common reading: at mean zero the center
occurs on both sides, and otherwise the sign determines a
common leaf. A common reading with that same erroneous name
is impossible.

## When one path occurs

It remains that $F,-F$ both use the same single path.
Consider a corner $x$ and its exact antipode $-x$.
They cannot both be leaves. The two list errors would
have the same orientation, hence distinct names since
point membership reverses. Each would cancel one list
change and $H$ could contribute at most two, contrary to
positive excess. Thus some center occurs. Equality of center
masses forces a center on each side.

We show that **all centers in either face have a single common
erroneous name on that face**. First, all static errors within
a face have the same name. To see this, take a geodesic
starting at a static error. Each change of name must mark
the arriving vertex in the newly traversed direction:
any previous mark is on an already traversed direction.
Thus no later static error can have a different name.

Suppose a center $x$ has a list error. Its antipode must be a
leaf with the very same erroneous name. Indeed another center
has the identical $H$ and could contribute at most zero excess:
the error at $x$ cancels one change unless the two errors are
identical, and another error adds at most one. With a leaf
and distinct erroneous names the two list errors would cost
two below baseline while the reading changes by only one.

Therefore the center error has the opposite orientation to the
leaf. On path zero it would be an omission at the empty reading,
giving offset $-2$. This is impossible by the loss capacity on a
move avoiding the error, as in the offset-three test above.
On path one it is a surplus with offset two. If the face has
dimension at least two, take a step in it in a direction not
marked at $x$. The gain capacity is $s-1$, so the next corner
must have an omission on its arriving list. All $s-1$ gains
are used there and its reading cannot gain anything. Thus it
is another center on path one. Its omission contradicts the
required surplus for a center with a list error.

Finally if the face has dimension at most one and a center
has a list error, its antipode is a leaf. Thus on that opposite
face the center mass is strictly below one. By equal masses the
first face too has just one center. This proves the common-name
claim in all dimensions. Now equality of the conditional mean
name index at the centers forces identical erroneous names
on the two sides at equal readings, a final contradiction.
