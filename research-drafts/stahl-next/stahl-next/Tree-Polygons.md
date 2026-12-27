# A two-dimensional boundary for the shortest odd cycles

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[What the stars count](Tree-Errors.md#what-the-stars-count) ·
[Two branches at a second point](Tree-Two-Signs.md#two-branches-at-a-second-point) ·
[Time simplices](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)

## The boundary identity

Put $k\ge2$, $l=2k+1$, $L=2k-1$. On $l$ points take cyclic
lists of $L$ sets of size $k$. An arc changes a single slot to
a Johnson neighbor, keeping the other slots fixed in their
order. The changed slot is distinguished. Identify rotations,
retaining the direction of traversal. We use formal sums of arcs
over the integers, identifying a reversed arc with its negative.

Start with any shortest odd cycle in the graph of disjoint
$k$-sets. Take its visits $U_i$ in order, with indices modulo
$l$. Make a polygon by deleting two consecutive visits. Its
$i$th arc goes from the list omitting $U_i,U_{i+1}$ to
the one omitting $U_{i+1},U_{i+2}$. Thus it changes the
slot $U_{i+2}$ to $U_i$. Both are neighbors of $U_{i+1}$ in
the disjointness graph, and are Johnson neighbors of one another.

Sum the boundaries of these polygons over **all oriented**
shortest odd cycles up to rotation, writing the result as $Z$.
We will construct a sum $B$ of elementary squares and triangles,
each varying at most two slots, and prove
$$
                            \partial B=-L Z .                     \tag{1}
$$
In particular a real score on arcs, antisymmetric on reversal,
that sums to zero around every elementary cell has total score
zero over the polygons.

The identity only uses the indicated actual changes of sets.
The dimension of the filling is two for every $k$.

## Projecting point exchanges

Adjoin a point $p$, so $n=l+1=2m$ with $m=k+1$. Use tree
paths to a complement on the $m$-sets. Read a visit by taking
the representative containing $p$ from its complementary pair
and dropping $p$. Then a step involving $p$ goes between
disjoint $k$-sets and a step missing $p$ goes between Johnson
neighbors. The complementary continuation repeats these labels.

Count directed cyclic orders of the point exchanges. Each such
order on an all-odd tree determines the initial set up to
complement by the [tree equations](Tree-Point-Forms.md#agreement-of-the-two-signs).
Thus we need no additional choice of labels. In particular
the stars at $p$ give exactly the oriented shortest odd cycles
above. Indeed a disjointness edge has a unique omitted point,
and lifts to exchanging it with $p$. An odd closed walk lifts
to a path to the complement, so each original point must occur
an odd number of times. Thus the least possible odd length is
$l$, and at equality the omitted points are a cyclic order
of the $l$ points. Conversely a star gives such a walk. Its
visits are distinct by the
[subforest argument](Tree-Errors.md#the-law).

One may also take a star and replace two consecutive exchanges
at $p$ by the direct exchange of their leaves. Call this an
order with one direct exchange. It has $L$ steps involving
$p$ and one direct step $uv$ on two leaves omitted from those
$L$ steps. Conversely every cyclic order of this form, with
consistent labels, expands uniquely to a star with a specified
consecutive pair. The direct step expands through $p$ in the
unique order permitted by its initial memberships.

Regard the $L$ steps involving $p$ as fixed separators around
the circle. There is one slot between each pair of successive
separators. Slide the direct step across its slot, from its
beginning to its end. At the beginning the slot therefore has
the label **after** the step, and at the end it has the label
**before** the step. This is exactly the polygon arc of the
expanded star, from $U_{i+2}$ to $U_i$ for the two-step interval
$U_i,U_{i+1},U_{i+2}$. Thus the sum of these slides, with all
choices just described, is $Z$.

## The squares and triangles

For $B$ take every point $q\ne p$ and every tree with degree
$L$ at $p$, degree three at $q$ and degree one elsewhere.
Use every directed cyclic exchange order once. The tree has
the central edge $pq$ and two steps missing $p$, each incident
to $q$. Name them $a,b$ so that in the forward order from $a$
to $b$ one does not pass $pq$.

The $L$ steps involving $p$ are again fixed separators.
Move $a,b$ within their own slots. If these are different slots,
the parameter region is the unit square, with coordinates the
two positions $x,y$ in that order. If the slots coincide the
region is the triangle $0\le x\le y\le1$. Use its usual
orientation in the $x,y$ plane in either case. Take its vertices
as the lists of labels on the open slots. Indeed, at a vertex
every move is at one end of a slot or the other, preserving the
specified order when moves coincide.

Each horizontal or vertical side makes one slide as above.
The diagonal of a triangle moves $a,b$ together. These exchanges
share $q$, so their composite is a direct exchange of the two
other leaves. Hence the diagonal is also a single arc. These
oriented cells, with multiplicities as specified, define $B$.

## Cancellation and the count of incident sides

On a nondiagonal side one moving step is at a separator while
the other slides. If the step at the separator is disjoint from
that separator, interchange their order. Both orders are valid
with the same labels outside the two-step interval. Since the
two steps coincide in time, the resulting side has the same
labels, including the two alternatives in the sliding slot.
The separator is not $pq$, so the names $a,b$ are unchanged.
A fixed coordinate zero becomes one or conversely in the new
cell. The induced orientations are opposite, including when
one cell is triangular. This cancels the disjoint cases.

For the remaining sides the separator must be $pq$. Indeed the
other endpoint of $a$ or $b$ is a leaf of $q$. The cyclic order
is $pq,\ldots,a,\ldots,b,\ldots$ when cut at $pq$. The only
possible incident sides therefore have $x=0$ at $pq$ just
before $a$, or $y=1$ at $pq$ just after $b$. Both carry the
**negative** of the forward slide of the other step. The
diagonal of every triangle carries the positive forward slide.

Count these contributions over one fixed order with a direct
exchange $uv$, including its labels. The two-component forest
can have different labelings, and we retain the specified one.

* A diagonal arises by choosing any $q$ other than $p,u,v$
  and expanding $uv$ through $q$. There are $n-3=L$ choices.
  The order of the two new steps is forced by the memberships,
  and they are consecutive with $pq$ outside their interval.
* An incident side arises by choosing one of the $L$ separators
  $pw$, choosing $q$ equal to either $u$ or $v$, and expanding
  $pw$ through $q$. Again the order is forced. The two
  non-$p$ steps are now $uv$ and $qw$, and the expanded
  interval is the collision of $qw$ with $pq$. This gives
  $2L$ choices.

These operations are reversible by composing the coincident
exchanges. In both expansions the prescribed original labels
lift, and the new tree fixes its labels up to complement.
The net coefficient for every forward slide is $L-2L=-L$,
proving (1).

## A winding test for the one-change problem

Give the $k$-sets any two-coloring. Call a polygon good when
reading its original $l$ labels in steps of two gives $k+1$
successive colors with at most one change. By
[the window calculation](Tree-Errors.md#what-the-stars-count)
and [the tight-path equivalence](Two-Spare-Paths.md#a-tight-path-version)
a good polygon proves the desired geodesic for the signing
obtained by using those colors at the sets containing $p$.

It now suffices to assign a real score as above with zero
circulation on the specified squares and triangles and
strictly positive circulation on every polygon that is not
good. Indeed if all polygons were bad, (1) would give a
contradiction. For this test it also suffices to use nonnegative
circulations on the bad polygons if at least one polygon
has positive circulation when all are bad. Constructing such
a score in general remains open.

## Replay

Run `python3 -B tree_polygons.py`. The checker cuts each arc
at its changed slot, records the other slots in cyclic order
and sums all signed coefficients in (1).

| $k$ | Polygon arcs | Triangles | Squares | Distinct arcs in the calculation |
|---:|---:|---:|---:|---:|
| 2 | 120 | 360 | 360 | 660 |
| 3 | 5,040 | 25,200 | 50,400 | 83,160 |

All final coefficients were zero.
