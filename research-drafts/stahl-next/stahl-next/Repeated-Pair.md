# Repeated exact pairs need crossed exterior lists

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Shortage direction](Pair-Row-Shortages.md) ·
[Exact match tests](Matched-Exterior.md)

## Result

In the [central band](Matched-Exterior.md#result) with
$q+r=n$ and a shortest four-unit interval with full
lists, suppose $H$ is any allowed pair other than
$PQ$. Among internal choices giving exact matches
of $H$,

* distinct choices have distance **at least three**,
* a family of diameter less than $r$ has size at most
  two.

Choices in the band at distance two always have an
intermediate in the band. Pair departures with arrivals
in the same pool as far as possible. The remaining
exchanges, if any, change rank in the same direction.

The proof also gives the following test for an individual
match. If **either** of the two residual names outside
$H$ is ever gained at an exterior first step on either
side, there is no other match of $H$ at distance less
than $r$.

## What a second match forces

Suppose $x,y$ are distinct matches of $H$ at distance
less than $r$. All four states at $xK,-xK,yK,-yK$ are
clean, and off the internal lists all four agree. At
$x$ the exterior rows are full and at least one column
is short by [the direction of shortages](Pair-Row-Shortages.md#result).
Thus the loss lists have the form
$$
                         D_u+\alpha,\qquad D_u+\beta
$$
with common disjoint $s$-lists on the rows $u\in K$
and two distinct loss extras independent of $u$.
This uses just the comparison between two rows of
a single column, since the common row lists already
use $2s$ changes. In an active cell, meaning a short
column $v\in V$ and any row $u$, write the two exterior
changes as
$$
             C+\alpha+\xi,\qquad C+\beta+\eta,\qquad
             C=D_u\sqcup B_v ,
$$
where $B_v$ is a common gain list of size $s-1$.
The gains $\xi,\eta$ are distinct and exclusive to
their respective sides, by off-column disjointness.

Each change set at $y$ on that same cell is at Hamming
distance at most two from **both** of these sets.
Indeed comparing after the exterior step, the internal
lists still read exactly and spend the entire baseline
distance. The same-side comparison is at distance less
than $r$, and the opposite-side comparison is at distance
less than $q$. Both excesses are even.

The displayed sets differ on four names. Thus each
set at $y$ must be an intermediate using every name of
$C$ and one of the two exclusive names from each side.
The numbers of losses and gains are $s+1,s$ respectively,
so the only possibilities are
$$
                         C+\alpha+\eta,\qquad C+\beta+\xi .
$$
Both must occur, since the two changes at $y$ are
distinct by the [array formula](Signed-Intervals.md#an-additive-array-of-exterior-distances).
This proves the size bound, since a third match would
require exactly the same two possibilities as $y$,
contradicting a cross comparison between $y$ and that
third match.

Write $H=ab$, $a\in LP,b\in RQ$, and denote the other
names of these pairs by $a',b'$. The forbidden two-sets
in [the first-cell test](Matched-Exterior.md#the-state-and-its-exterior-changes)
are $\{a',b\},\{a,b'\}$. Since $D_u$ range over all
common loss lists, every present name off the internal
lists occurs as a loss somewhere, on one side or both.
Neither $a'$ nor $b'$ can therefore be in a common gain
list at $x$. Nor can it be exclusive in an active cell.
Indeed, either of $\xi,\eta$ now occurs with **both**
loss extras, using $x$ and $y$. This proves the
individual-match test by interchanging $x,y$ as well.

There are at least three short columns. If there are
$d$, the common gain lists cover $sr-d$ of the $sr+1$
absent names outside the internal lists. The two
unavailable names and the two exclusive gains need
at least four places outside these common lists.
Thus $d+1\ge4$.

## An intermediate at distance two

Suppose $d(x,y)=2$ and take a common neighbor $w$
in the band. At $wK$ the state is clean. Indeed a mark
could move on only one step of $x,w,y$, so the other
step requires reading $H$ at the error. This is
impossible since $H\ne PQ$. A clean neighbor is at
$H$ or one of its two singletons. Likewise for $-wK$.

For every active exterior cell let $T=K-u+v$.
The interval $xT,-xT$ is a shortest four-unit interval
with full lists by [alternating shortages](Alternating-Shortages.md#result).
Both endpoints have offset zero, so $wT,-wT$ have
offset one. At every one of these four vertices
$a',b'$ are absent. Indeed neither is gained at the
exterior step, and their values coincide at the two
new endpoints.

Suppose $wK$ has a singleton reading, say $a$. Take
any active step from $wK$ avoiding both $a,b$ in
$D_u$, possible since $r$ is at least three. The list $D_u$ is lost at $wT$ since these
names have changed at both $xT,-xT$ and so keep their
new values at $wT$. At offset zero this uses all
$s$ losses. The step to offset one is therefore full
and retains $a$. Compare with the original endpoint
$JK$ with reading $bb'$. At $wK$ the excess from it
is three. The exterior step increases the distance by
one, still below $q$ by the band. Its changes must
meet the names distinguishing $wK$ from $JK$.
The losses are all outside the internal lists and
avoid $a$. Thus the step gains either $b$ or a name
on an internal list, since $b'$ is absent at $wT$.

Let $M$ be the names differing between $wK,-wK$,
so $M$ contains all internal lists. Put
$f=E(wK,-wK)$, the distance of their two ordinary
readings. If $F$ is the exterior change above, the
remaining distance $r-1$ gives
$$
                         3-f-1+2|F\cap M|\le2 .
$$
For $f\le1$ this excludes every internally
distinguishing name, forcing the gain of $b$
since $a$ stays and $b'$ cannot be gained.

When $f=2$ the two readings are different singletons.
Take two distinct active columns in a row avoiding
both members of $H$. From $wK$ in the first column
and $-wK$ in the second, the preceding argument forces
full steps each gaining a member of $M$. These members
are distinct by opposite membership at the starts.

Keep the first step fixed and move the second to any
other row in its column. It is still full. Otherwise
its excess is at most $-1$ by the offset change, and
the [off-row comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor)
at the remaining distance $r-2$ gives excess at least
$3-2-1+1+2=3$. Here the first step's gain in $M$
contributes two whether or not the other step also
changes it. Since the second step is full, its gains
are independent of row, so the two steps still gain
distinct members of $M$. The same off-row comparison
now gives excess at least $3-2-1-1+2\cdot2=3$, a
contradiction.

For $f=1$ the missing $b$ itself lies in $M$ and
cannot be gained. For $f=0$ the other side also
reads $a$. Both sides must gain $b$ in two different
active columns of the chosen row, impossible by
off-column disjointness for this shortest three-unit
interval. Finally if there is no singleton on either
side then $w$ is an adjacent repetition, excluded by
[isolation](Matched-Exterior.md#propagation). This
proves the result.
