# A shortest three-unit interval with ordinary internal ends

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Boundary case at three](Adjacent-Three.md) ·
[Nearest ordinary readings](Nearest-Ordinary.md) ·
[Six coordinates](One-Step-Faces.md#six-coordinates)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
suppose
$$
                 q+r=n+1,\qquad q\ge2r+1,\qquad r\ge4 .
$$
For any shortest four-unit interval and any of the central
polynomial constructions in [nearest ordinary readings](Nearest-Ordinary.md#a-necessary-contact),
there are **equal ordinary readings at distance $q-1$**.
They can be taken at $x,-y$ with $x,y$ adjacent in one
of the faces used. In particular after complementing the
second endpoint on the whole ground these two vertices
give a shortest three-unit interval. Both internal ends
before full complementation read every point list correctly.

Use the notation there, with the fixed exterior understood,
and suppose there is no such adjacent match. An ordinary
reading means a clean singleton or pair. As before a face
is paired if both sides use the same set of ordinary
readings. In the face coordinates use $x$ for a vertex of
the first side and $-x$ for its exact antipode on the other
side. For each ordinary reading the positions where it
occurs on the two sides are separated by at least two
in these coordinates.

We make three changes to [the six coordinates](One-Step-Faces.md#six-coordinates).
They concern lower paired faces with ordinary vertices,
the two kinds of paired faces of dimension four, and
the choice of sign in dimension five.

## Paired faces of diameter two

In dimensions at most four a paired face with ordinary
vertices must have diameter two. Its free choices are
$J(4,2)$, $J(5,2)$ or $J(5,3)$. Use free pairs to index
the positions, taking complements when necessary.
For any ordinary reading its positions on the two sides
are disjoint as pairs across the sides. Thus on each
side its positions form a clique, since at most three
points remain after excluding one opposite pair.
There are [at most two ordinary readings](Nearest-Ordinary.md#a-smaller-restriction-on-the-two-sides),
incident if two. Recall the two paths for all other
vertices:
$$
                L,\ \varnothing,\ R
           \qquad\text{and}\qquad LPQ,\ PQ,\ RPQ .
$$
Call a vertex marked if it has an error on a point list,
and call its point the mark. On a step between two errors
a change of erroneous name requires a moving mark at one
end. A step between paths requires a moving mark at both
ends. For a clean vertex adjacent to a marked vertex with
a different reading, the mark must move. We keep the
[leaf orientations and offset tests](Three-Step-Faces.md#the-other-clean-vertices).

### An ordinary reading outside the paths

Suppose a paired face as above has an ordinary reading
$A$ outside the two paths. Write $B$ for the other
ordinary reading if present. We show that all exact
pairs have at least one marked member, and on each side
all marked vertices use a single path, opposite to the
path of the marked vertices on the other side.

First, every vertex without an ordinary reading is marked.
Starting from $A$, a step to such a vertex requires a
mark moving on that step: an error requires a reading
change, and a clean empty or triple reading cannot be
adjacent to a clean vertex. For a vertex at distance two
choose a geodesic avoiding $B$ at the intermediate. This
is possible since the four choices are not a clique. If
the intermediate reads $A$ we are done. Otherwise its
mark is on an already exchanged point. Thus the last
step cannot reach a clean empty or triple vertex or a
static error.

An exact pair cannot have two ordinary readings. Suppose
it has $A$ at $x$ and $B$ at $-x$. Take $B$ at $y$
and $A$ at $-z$. Both $y,z$ are at distance two from
$x$. The two grids of intermediates have a common
position, by the four-cycle argument in
[the smaller restriction](Nearest-Ordinary.md#a-smaller-restriction-on-the-two-sides).
On each side at that position one has either ordinary
$A$ or a mark with reading $B$. Indeed ordinary $B$ is
excluded by adjacency to the other side's $B$. From
$A$ a mark must use the first step, so its reading
cannot differ from $B$ on the last step to $B$. None
of these pairings gives positive excess at exact antipodes,
since $A,B$ differ by one bit and any single list error
cancels a change.

If both members of an exact pair are marked they use
different paths. Otherwise by the
[same-pair test](Three-Step-Faces.md#antipodal-pairs-on-the-same-path)
one would be a center at offset two opposite a leaf
with the same erroneous name. Take a step avoiding that
point, possible with at least two free absences. The
gain bound forces an omission on the arriving list with
no new reading name, giving a path-one center with an
omission. The opposite leaf cannot switch paths on this
step. Nor can it reach an ordinary vertex since its
triple reading would change with its mark unmoved.
This contradicts the same-pair test at the new center.

Give the first side a binary value at each position, its
path at a mark and the other path than its opposite
otherwise. Use complementary values on the second side.
We claim that at every step changing value, **every mark
at either end on either side moves**. The only remaining
issue is an edge between a mark and an ordinary vertex
with the same reading $B$. The opposite of that mark
is marked too, since either ordinary reading would
differ in at most one bit against a list error.
For $B=PQ$ the ordinary end
cannot be assigned path zero: its opposite on path one
would be marked and could differ in only one reading
bit. For $B=L$ or $R$, let the marked end be $u$ and
the ordinary end $v$. To change value, $-v$ must be
a path-zero mark. It must be the other leaf by positive
excess. On the switch to $-u$ the latter cannot be a
leaf. Two marked leaves on different paths would mark
the same arriving point in a switch towards path one,
forcing opposite leaf names and four reading changes.
Thus $-u$ is a center on path one with a moving mark.
But $v,-u$ are at distance $q-1$ and their readings
differ by three bits. The mark at $-u$ has unchanged
membership against $v$ since it moves between $-u,-v$.
It adds a fourth change above baseline, impossible by
minimality of $q$.

If the binary value varies, it must be a cut by one
free point $j$, with every mark on $j$. To check this,
choose any mark at each position from its two sides.
At a crossing $u,u-i+j$ the two marks must coincide.
If they are $j,i$ respectively, the common neighbor
$u-i+l$ for another absent $l$ preserves the mark of
each. For $i,j$ use $u-c+j$ for another present $c$.
Either is impossible. Once the marks coincide, the
[layer propagation](Five-Step-Faces.md#switching-paths-on-a-face)
gives the full cut, complementing the free choices first
if necessary. The argument allows any choices of marks.

Now take $A$ at $x,-y$. If $x,y$ are in the same layer
of the cut, every intermediate in their grid keeps $j$
fixed. Hence it must be ordinary on both sides by
adjacency to $A$, which is impossible. If they are in
different layers, the two intermediates in the layer of
$x$ must be ordinary on the first side, and the other two
ordinary on the second. None can read $A$ by the opposite
adjacencies. This would place $B$ at adjacent positions
on opposite sides. This contradiction proves constancy.

## The middle square on four free points

On paired faces of dimension at most three with a single
ordinary reading on the paths we need two odd coordinates
consistent with those [where ordinary readings are absent](Nearest-Ordinary.md#two-coordinates-where-ordinary-readings-are-absent).
Such a face has free choices $J(4,2)$. Its ordinary
vertices occur at just $x,-y$, with $x,y$ opposite in
the octahedron. The other four positions form the middle
square. Every proper paired subface is contained in this
square and is a vertex or edge.

### A singleton

Suppose the reading is $L$, interchanging the endpoints
for $R$. At each square position both sides are marked.
Indeed neither a clean empty or triple vertex nor a
static error can neighbor a clean $L$. The possibilities
are path zero, or a triple $LPQ$ with an omission on
the arrival. A path-one center would require changing
three reading bits. A mark at reading $L$ itself is
impossible. Against path zero both surpluses would
cancel changes at exact antipodes. Against $LPQ$ the
two errors would also be distinct since the same point
at reversed membership would require opposite leaf
names. Hence every exact pair on the square uses both
paths and both marks move in the step from the ordinary
singleton.

On the grid of moves from $x$, path zero retains a
surplus on the departure while losing $L$. Path one
loses the entire natural departing list, so the loss
capacity forbids both paths in a row. In a column
path zero gains the entire arriving list, whereas path
one gains both $P,Q$. The gain capacity again forbids
mixing. Thus on each side the square has a single path.

### The pair $PQ$

Here every square vertex has an error, since it neighbors
a clean vertex. From the clean pair any step to path zero
must reach the empty reading with a surplus on the
departure. Indeed a path-zero leaf differs in three bits.
This step uses the entire loss list and forces the same
surplus throughout the row. The other vertex of the row
cannot retain reading $PQ$ at offset two since the
exchange within the row gains a full natural list. Hence
on each side path zero occupies whole rows. The rows on
the second side correspond to the same row partition
of the square, with the two departures interchanged.
No row is on path zero on both sides.

There cannot be just one path-zero row between the
two sides. On that side, the other row is on path
one. Its two vertices must be marked by the switches
from the first row. Each is in an exact same-path
pair. A leaf there would be a triple with an omission
on the arrival from $PQ$, which does not move on the
switch within a column. Hence both are marked centers,
necessarily at offset two with surplus on the departure
of their row. The step within this row avoids the mark
and forces an omission on the arrival, impossible.

When both rows on one side are on path zero, all pairs
on the square are different with the same orientation.
If each side has one path-zero row, the two coordinates
for different pairs in [the exchange test](Nearest-Ordinary.md#all-pairs-different)
apply on the square, using its averages at the face
center. In detail, the switches between rows and their
opposites all mark the point of the path-zero surplus.
Indeed the path-one end must mark a moving point and
cannot be a leaf by the same column argument. Its
opposite is a path-zero center marked at the departure
of the other row. The two centers differ by only two
reading bits, so their marks have to be the very same
erroneous name, since otherwise both cancel changes.
Thus the path-one end omits the same point-list name
that is surplus at its opposite. These indices are
constant along each row. They differ between the two
path-zero rows, as otherwise a switch from path zero
to one would have identical errors at its ends. This
would leave no savings on the moving lists to pay for
the two reading changes. The two different-pair
coordinates cannot vanish together, by the coefficient
of the path-zero index.

If neither side uses path zero, all square pairs are
same on path one. Use the [same-pair coordinates](Nearest-Ordinary.md#all-pairs-same)
with averages on the square. To verify the argument,
no center can have a list error: it would be a surplus
center of offset two and one of its two square steps
avoids the mark, giving a forbidden center omission.
All centers on one side therefore have one static index
by geodesic propagation on the square. At least one
center occurs per exact pair, since leaves are erroneous.
If both sides have centers, different indices give a
fixed comparison. In a tie each pair has exactly one
center. At each crossing between leaf and center the
leaves there and at the opposite crossing mark the
arrival. Thus the other square direction stays on the
same classes, and the parallel crossing again marks
the same point. Each leaf layer has a single index
and these two indices differ by the forbidden reversal.
This gives the same contradiction as on the full faces.

### Assignment through dimension four

On paired faces with no ordinary vertex use
[the two coordinates](Nearest-Ordinary.md#two-coordinates-where-ordinary-readings-are-absent)
unchanged. On a paired face with an ordinary reading
outside the paths, in dimensions through four, use the
constant binary orientation just proved as a signed
first coordinate and zero as second. Its sign is positive
when the first side is assigned path zero. On the
three-dimensional faces with a single ordinary reading
on the paths use the square prescriptions, using just
the signed first coordinate for a uniform orientation.
These are odd assignments. They have no vanishing
positive sum along any chain of such paired faces.
In fact the only nesting still to check is inside
a face with an ordinary reading outside the paths.
Every subface inherits its orientation wherever defined:
each exact pair has a mark, and its marked path fixes
the orientation. In particular any middle-square rule
below it is the uniform one. Paired four-dimensional
faces with just one ordinary reading on the paths will
be assigned separately.

## Three readings on six free points

In a paired $J(6,3)$ with three ordinary readings there
is at least one side on which no proper subface contains
all three. For three singletons this follows since a
proper subface has diameter at most two and cannot have
three pairwise nonadjacent vertices: in $J(5,2)$ that
would require three disjoint pairs.

Otherwise take as endpoints the two singletons or the
two pairs. Suppose each side has witnesses to all three
readings in a proper subface. The two endpoints are at
distance two on each side. Use actual free triples as
positions on both sides as in [one-step faces](One-Step-Faces.md#three-readings-on-six-free-points).
Thus matching ordinary readings across sides require
positions at distance at most one, since positions at
distance two or three give the forbidden adjacent or
exact match.

### The two grids

Normalize to two singleton endpoints by complementing
all bits and free triples in the case of two pairs.
The capacities retain their form with $z$ replaced by
$1-z$. In this normalization the endpoints have offsets
zero, their residual readings differ on two bits,
and the third reading is their union. Write $1,2$ for
the two endpoints, $3$ for their union in bit notation,
ignoring any common bits.

Every one of the four intermediates in either grid is
clean at $3$ or bears a surplus at one of $1,2$ by
[the two-step interval calculation](One-Step-Faces.md#three-readings-on-six-free-points).
At a surplus with reading $1$ the full step from the
first endpoint gains an extra name on the list of
the other arrival. This gain set is determined by
the arrival alone, giving the same reading and surplus
point on the whole column. Likewise reading $2$
with a surplus gives an entire row. Explicitly if
the first endpoint is $x$ and the cell is $x-i+j$,
the surplus at $2$ is on $i$, the unused arrival
from the second endpoint. Consequently there are just seven
patterns: clean, or a nonempty set of rows or of columns.

### A forced extension

Suppose an erroneous cell $u$ at reading $h=1$ or $2$
and a clean $v$ at $3$ on opposite sides have free
triples at distance two, with the surplus point of $u$
present at $v$. Then **either the position complementary
to $v$ on the side of $u$ is clean at $h$, or the position
complementary to $u$ on the other side is clean at the
other endpoint reading**.

Indeed the surplus cancels a list change and the
readings differ by one, so the excess is zero.
As in [the exchange test](Nearest-Ordinary.md#the-exchange-test-at-the-last-gap)
the steps from $u$ and $v$ to the indicated complementary
positions are full. They exchange the same two free
points, leaving the surplus point unmoved. Their gain
sets coincide since both offsets are one and the
common gain list has size $s$.

At the new vertex from $u$, the offset is zero. If
clean it has reading $h$: correcting the surplus uses
the one extra loss beyond the natural lists. Otherwise
the reading can only be a subset of the old reading
with one bit removed, and there is still a surplus.
To check this, a new omission on the arrival would
require losing the old surplus and gaining one residual
bit with none lost. In the original singleton case
the old erroneous reading is $L$ or $R$, whereas the
only possible new ordinary-offset reading with an
omission is $PQ$. In the complemented case the old
erroneous reading in normalized bits is $LR$ (originally
$PQ$), whereas a normalized omission now requires the
complement of $L$ or $R$. Neither permits the required
inclusion. An omission off the arrival cannot fit the
loss capacity. This leaves a surplus and the gain
set is the full natural list on the arrival.

Thus if the first conclusion fails, the step from $v$
also gains exactly that list. A remaining error there
can only give the reading one bit below an endpoint
with a surplus. Indeed an omission off the arrival
would keep reading $3$, impossible since $3$ is
originally either a pair containing the erroneous
singleton $L$ or $R$, or a singleton in $PQ$ in the
complemented case. Neither supports such an error.
With a surplus it would have to be on the departing
list, since no extra gain is available. The new
reading would be empty in
the original singleton case, or a single member of
$LR$ in the normalized pair case. Each differs in
just one bit from the erroneous reading at $u$, and
its mark and the surplus at $u$ would cancel two
changes at exact antipodes. Thus the new vertex from
$v$ is clean. It cannot have reading $h$ opposite
the surplus at $u$, proving the second conclusion.

### The finite comparison

The [short check](ordinary_grids.py) encodes exactly
these tests, allowing surplus locations without any
restriction by pool. Fix the first pair of triples
as masks $7,25$ by permutation. On each side choose
one grid pattern and an additional clean position at
$3$ so the three witnesses have a common fixed bit.
Within a side allow excess at most the free distance
through distance two. Across sides require nonnegative
excess, strict at complementary triples. For these
tests take the reading distance plus one per error
at a point of unchanged membership and minus one
at a changed point. At equal surplus locations charge
zero instead for both errors together. This weakens
only the within-side upper test since the actual
charge is nonnegative there and complementary triples
cannot have the same surplus point.

There are 984 choices after these comparisons and
the matching restriction at ordinary readings. None
allows all the forced extensions, even testing each
separately against the originally chosen vertices.
Replay with

~~~sh
python3 -B ordinary_grids.py
~~~

## The six coordinates

Use the [one-step construction](One-Step-Faces.md#six-coordinates)
with these changes.

* On paired faces through dimension four use the last
  two coordinates as [assigned above](#assignment-through-dimension-four),
  except for dimension four with just one ordinary
  reading on the paths.
* For a paired five-dimensional face with three ordinary
  readings in $A$, use $u+\sum_{H\in A}v_H$ on the side
  whose **opposite** has no proper subface containing
  all three, and its negative on the other. Break ties
  arbitrarily.
* For the exceptional paired four-dimensional faces
  just set aside use a new generic vector in the first
  four coordinates, with opposite signs on opposite
  faces. Choose it outside all spans of at most three
  other possible first-group vectors.

The last choice cannot occur on a vanishing chain,
since below such a face at most one ordinary vector
can occur up to sign, and above it there are just two
dimensions. In the five-dimensional three-reading
case cancellation would require all three lower
choices on the side excluded by the sign rule.
All other [cancellation arguments](One-Step-Faces.md#six-coordinates)
apply unchanged, since the faces used have diameter
at most three, below $r$. This contradicts Borsuk–Ulam
and proves the assertion.
