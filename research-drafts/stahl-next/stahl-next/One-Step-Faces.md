# A negative excess within one of the three-unit distance

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two-step faces](Two-Step-Faces.md) ·
[Three-step faces](Three-Step-Faces.md)

## Result

For every saving in the [actual marked setting](Opposite-Slices.md#two-distances)
and every monotone complementary extension,
$$
                             q+r\le n+1 .
$$
We separate the last two face dimensions from the lower
ones. The key is that on a six-point face, three paired
ordinary readings require two of them to be at maximum
distance on the **same** side.

Assume $m=n-q$, $r-m=2$ by [two-step faces](Two-Step-Faces.md#result).
Then $q\ge2r-1=2m+3$ and $q\ge7$ by
[$n\ge2r+3$](Three-Residual-Colors.md#result).
Keep the $S^6$ construction and all notation from
[two-step faces](Two-Step-Faces.md#result). In particular
ordinary readings here mean those at ordinary clean
vertices, and a face is paired if the sets of ordinary
readings on both sides agree. The faces used have
$|2p-q|\le4$, so $p,q-p\ge\max(m,2)$ by integrality.
All the band conclusions still hold. Within a face
$E\le2$ except possibly at distance three when $r=3$.
Between $x,-y$ on opposite sides $E\ge1$
when $d(x,y)\le1$.

We first give the argument for $r\ge4$, then justify
the modifications for $r=3$ at the end. In particular
the latter case will still have the ordinary diameter
bound on every paired face.

## At most three ordinary readings when the diameter bound holds

On either side of any face used, at most three ordinary
readings occur. Indeed by the
[four-cycle description](Three-Step-Faces.md#four-ordinary-coordinates)
the only alternative is all four singletons and no pairs.
In this alternative take a shortest path in the face
between ordinary readings $P$ and $Q$ (using the
abbreviations $P,Q$ for $P_0,Q_0$). It has length at most
three. There is no other ordinary vertex inside the path
by minimality and since changing between distinct clean
singletons takes at least two steps.

A neighbor with an error of a clean $P$ or $Q$ must mark
a moving point, since the reading must change and an
error off the step would cost another unit. A clean empty
or triple reading cannot be adjacent to these clean
vertices by the [offset test](Three-Step-Faces.md#the-other-clean-vertices).
Along the path the mark must now stay on a point already
exchanged. Indeed for a change between distinct errors
one of the ends must mark the step. Thus a clean empty
or triple vertex still cannot be reached, and the final
step to $Q$ is also impossible.

The ordinary vectors of any such set of readings are
linearly independent. This follows directly from the
formulas $v_i=e_i$, $v_{ij}=e_i+e_j-e_k-e_l$. The
possible triples are three singletons, one pair with
its two singletons, or two incident pairs and their
common singleton.

## Matches two steps apart

Let $G$ be a paired face of dimension at most five.
A match means equal ordinary readings at $x,-y$, and its
distance here is $d(x,y)$, either two or three. The latter
is possible only on $J(6,3)$, where each $x$ has just one
vertex at distance three. Thus a repeated reading on one
side must have a distance-two match.

At a distance-two match use
[the two arrays](Two-Step-Faces.md#the-two-arrays-at-a-match)
on the two-by-two grid of changes towards $y$ from $x$,
using the same changes from $-y$. The complementary pair
has distance $m+2=r$ and excess three. Again there is a
common change set $W_{ij}$ of size $2s$ and two different
extras $\lambda,\mu$ independent of the cell. We spell out
the consequences because the number of repetitions has
changed.

* If both extras are residual, the argument there gives
  $W_{ij}=N_{ij}$, the natural changes. Each side produces
  four occurrences of a new ordinary reading, different
  on the two sides. For a matched singleton the two new
  readings are pairs containing it. For a matched pair
  they are its two singletons.
* If both extras are outside the four residual names,
  the calculation there gives a match of $PQ$ with the
  two static omissions or the common departing point
  described there. The calculation uses only that there
  is a cell off a specified row or column.
* If only $\lambda$ is outside, then off any row or column
  of that name $W_{ij}=N_{ij}$. On the $\lambda$ side this
  gives an error with the original reading. On the $\mu$
  side it gives at least two occurrences of the same new
  ordinary reading. For an original pair, the error
  forces that pair to be $PQ$, so the new reading is a
  singleton. For an original singleton, $\lambda$ would
  have to be on an arriving list, with a surplus giving
  that singleton leaf off its column. In its column the
  $\mu$ side misses the natural change on $\lambda$ and
  has no other error. Thus the reading is a triple leaf
  obtained by two gains from the original singleton. This
  contradicts the leaf orientation on the arriving point,
  exactly as in the case of two extras on the same list.

A singleton cannot have a distance-two match. Otherwise
the first case gives two different repeated pairs, one of
them different from $PQ$. This latter pair must have a
distance-two match of its own, again using the first case.
Together we obtain at least two distinct singletons and
two pairs on the paired face, impossible. Thus every
singleton occurs at most once on either side. The first
and third cases for a matched pair are now impossible as
well by repetition of a singleton.

We have proved that **every distance-two match is of
$PQ$**, with just the static or common-point alternatives.
On $J(6,3)$ every other ordinary reading is unique on each
side and has identical position in the six free coordinates
on both sides. Indeed $-y$ then has the same free triple as
$x$. In what follows positions always use the actual free
triple on the side in question.

## Three readings on six free points

Suppose $G$ is a paired $J(6,3)$ with three ordinary
readings. On either side, no proper subface contains
all three. We first show why two distinct singletons, or
two distinct pairs, aligned at identical positions on
both sides must be at distance three.

These two readings have Hamming distance two and cannot
be adjacent with clean lists. Suppose their positions
are at distance two. On each side the two-exchange
interval has excess two. All four intermediates on its
two-by-two grid use full steps in both directions and
change only names distinguishing the endpoints. Thus the
readings keep the common bits, varying on just two bits.

* For singleton endpoints, intermediates have offset one,
  so are either clean with the union pair, or have a
  singleton and one surplus.
* For pair endpoints, intermediates have offset zero, so
  are either clean with the common singleton, or have a
  pair and one omission.

Any error is on a list of one of the four exchanged points.
Compare a cell on the first side with the diagonally
opposite cell on the other side. They differ in all four
exchanged points, so their two positions have distance two.
In terms of the antipode on the face this means $d(x,y)=1$
for the compared vertices $x,-y$, requiring positive excess.
But every error cancels a list change, and two errors have
distinct names since their orientations agree. The reading
distance is at most the number of errors, a contradiction.

This proves the desired separation whenever there are two
singletons, or two pairs aligned on both sides. The only
remaining case uses a pair $PQ$ and a second pair $B$,
with a distance-two match of $PQ$. We show that this
case cannot occur. At such a match let $x$ be its first
position and let $z$ be the position of $B$ there.
Suppose $x,z$ have distance two. From $x$ consider the
two grids of first steps towards $z$ and towards the
antipode of the matching vertex. The grids overlap since
both sets of two departures and both sets of two arrivals
are drawn from respective pools of size three.

At a shared cell the match grid requires an error, while
the interval to $z$ requires either a clean singleton or a
pair with an omission, as above. The static match is
impossible: the interval to $z$ cannot use a static error.
In the common-point alternative the distinguished
departure $c$ has not moved at this cell and bears an
omission, with reading $PQ$. Hence $c$ belongs to the
departures towards $z$, since it is present at $x$ and
only distinguishing lists can have errors. Now use $c$
itself with the same shared arrival. The match grid
requires the empty reading, impossible on the interval
to $z$.

It follows that $x$ and $z$ have distance three, and
likewise on the other side. But $B$ occupies the same
position on the two sides. This would align the two
matched $PQ$ positions as well, contrary to a distance-two
match. We have proved in every case that two of the three
readings occur at unique complementary triples on a side.
No proper subface contains both.

## The lower four dimensions

On paired faces of dimension at most four we use just
the [last two coordinates](Two-Step-Faces.md#finishing-with-two-coordinates)
of the two-step proof. We verify that a positive sum along
a nested chain of such faces cannot vanish.

Every ordinary occurrence here has a distance-two match,
so is $PQ$ with the same two alternatives as before.
The [switches](Two-Step-Faces.md#path-switches-on-a-paired-face)
and [pure sides](Two-Step-Faces.md#pure-sides-in-the-presence-of-a-match)
arguments apply. Indeed there is at most one extra point
beyond the four used in the grid. A second departure or
arrival remains available for the switch comparison. The
clean $PQ$ vertices in the presence of a match on these
faces form a clique on each side of size at most three,
since they are all at distance two from a fixed vertex
after taking the antipode on the other side. This uses
$J(4,2)$, $J(5,2)$ or $J(5,3)$. As before a geodesic can
avoid the clique by using nonadjacent choices of first step
at distance two.

Thus the [two-coordinate proof](Two-Step-Faces.md#finishing-with-two-coordinates)
applies with only the following two changes in counts, needed
if the largest face has diameter two.

* For a pure path with no ordinary readings, shared center
  index on opposite sides allows at most one center per side
  on $J(4,2)$, or three on the five-point faces. This cannot
  cover the six or ten exact pairs respectively.
* For both sides mixed, vanishing forces the same path-zero
  index and equal conditional means of the path-zero readings.
  The possible readings are the center and the same single
  leaf on both sides, so every reading used on one side is
  used on the other. Choose the side of free rank two.
  Its path-zero vertices are all pairs on the three or four
  free points other than the switching point. For each used
  reading choose an occurrence on the other side. Its
  antipode includes the switching point and one further
  point. Every pair on the first side with this reading
  must avoid that further point, by the required distance
  two for identical errors and readings. At most two such
  families cannot cover all pairs: take a pair containing
  both specified points, or the single specified point
  if there is just one.

## Six coordinates

Use the first four coordinates on every unpaired face
exactly as in [choosing unpaired readings](Two-Step-Faces.md#choosing-unpaired-readings).
Use just the last two on paired faces of dimension at most
four as above. It remains to assign the first four on
paired faces in dimensions five and six. All unspecified
coordinates are zero.

Choose $u,w\in\mathbb R^4$ both outside the span of every
three or fewer ordinary vectors, with $w$ also outside
every span of $u$ with two or fewer ordinary vectors.
This avoids only finitely many proper subspaces.
On opposite faces choose opposite signs, arbitrarily.

* On a paired six-dimensional face use $\pm u$.
* On a paired five-dimensional face with at most two
  ordinary readings use $\pm w$.
* On a paired five-dimensional face with three ordinary
  readings in the set $A$ use
  $\displaystyle\pm\big(u+\sum_{H\in A}v_H\big)$.

Extend on the barycentric subdivision and use Borsuk–Ulam
to get a nested chain with positive weights and vanishing
sum. If it contains a paired five-dimensional face with
at most two readings, then any ordinary vectors chosen
below it come from that set. A six-dimensional face above
it contributes at most one further ordinary vector or
$\pm u$, so $w$ cannot cancel.

If a paired five-dimensional face with three ordinary
readings occurs, any six-dimensional face above it is
also paired. Indeed both sides already contain all three
readings and cannot have more. Such a six-dimensional face
must occur to cancel the $u$ component modulo their span.
By independence of the three vectors the
lower choices must now realize all three readings with
one common sign. This puts them on one side of a proper
subface of the five-dimensional face, which we proved
impossible.

If neither kind of paired five-dimensional face occurs,
a paired six-dimensional face is impossible too. Its
ordinary set covers all choices below it and has size
at most three, so $u$ cannot cancel. We are left with
only unpaired faces and lower paired faces. The
[unpaired-reading argument](Two-Step-Faces.md#choosing-unpaired-readings)
excludes all unpaired faces in the chain. The last two
coordinates on the remaining lower paired faces cannot
vanish either, completing the contradiction.

## The three-exchange boundary

Suppose now $r=3$, $m=1$. We give the additional checks
needed since ordinary readings within a face of diameter
three may differ in three bits. A pair and a singleton
outside that pair will be called nonincident. On either
side there cannot be two disjoint ordinary pairs since
$E\le3$ within the face. Moreover **the nonincidences
between distinct readings form a matching**. Indeed
nonincident readings can occur only at distance three,
and the vertices at that distance from a fixed vertex
form a clique in any face used. Two different ordinary
singletons cannot be neighbors, nor can two different
ordinary pairs.

Say a reading is spread on a side when it occurs at
two nonadjacent vertices there. If it is also present
on the other side, it has a distance-two match by the
same clique observation. The grid calculation in
[matches two steps apart](#matches-two-steps-apart)
through its three bullets needs no pairing hypothesis
or diameter bound on the readings. For a distance-two
match of a singleton it gives the two incident pairs,
one spread on each side. For a distance-two match of a
pair other than $PQ$ it gives the two constituent
singletons, one spread on each side. Indeed the four
cells of the grid include nonadjacent positions.

Thus on a paired face in **any** of the dimensions
used, no singleton or pair other than $PQ$ has a
distance-two match. Starting with one would propagate
such matches along the four-cycle with the edge $PQ$
deleted. This remaining path connects every singleton
and includes two disjoint pairs. Their presence on one
side is impossible.

### A grid between nonincident readings

Suppose on a single side there are a singleton $a$ at
$x$ and a nonincident pair $B$ at $y$. We show that
at least one of the following occurs on this side:

* a spread singleton belonging to $B$,
* a spread pair containing $a$ and one member of $B$,
  different from $PQ$.

The interval from $x$ to $y$ has distance and excess
three. Again its common lists are full since $n-r<q$.
Write $A_i,B_j$ for the natural lists of the three
departures and three arrivals respectively. From the
low end $x$ the losses and gains on the grid are
$C_i,D_j+\lambda$, and from the high end $y$ the
reverse gains and losses are $C_i,D_j+\mu$, with
common lists of size $s$. The extras are distinct.
The entire pool for $C_i$ consists of the departing
lists and $a$. The pool for $D_j,\lambda,\mu$ is the
arriving lists and the pair $B$.

At least two rows have $C_i=A_i$. Otherwise a row
missing a natural loss would have to lose $a$ as its
replacement, since a different point-list change
would give a second error. Only one row can do this.
Use two correct rows throughout.

If both extras are in $B$, all $D_j=B_j$, since one
natural list replaced in part by another costs two
errors. The reverse neighbors have the same singleton
$B\setminus\{\mu\}$ throughout. If $\lambda$ is in
an arriving list, off that column it already uses
the error at the low end, forcing $D_j=B_j$.
Likewise for $\mu$ at the high end. Consequently if
just $\lambda$ is on a list we get the same spread
singleton as before. If just $\mu$ is on a list we get
the spread pair $\{a,\lambda\}$. Here the reverse
neighbors off that column have an omission at reading
$B$, forcing $B=PQ$, so the new pair is different
from $PQ$.

Finally two list extras must be in the same column,
since otherwise using the column of one at the other
end gives two errors. Away from their column the low
end neighbors have reading $a$ and a surplus on that
column. In the column the low end neighbors have
an omission of $\mu$ and gain both residual names in
$B$, since there is no room for another error. This
gives the opposite leaf orientation at the same point
while retaining $a$, impossible. This proves the claim.

In particular **a paired face has no nonincident
readings** by the propagation result. Hence all the
arguments above about paired faces apply verbatim,
including the at-most-three bound, the separation on
six free points and the two coordinates in low dimensions.
For the six-point argument, a repeated singleton still
gives a distance-two match since each vertex has just
one vertex at distance three.

### Two opposite nonincidences

On any face, paired or not, the following occurrence
is impossible for distinct names $i,j,l$ along the
four-cycle:
$$
             l,\ ij\quad\text{on one side},\qquad
             i,\ jl\quad\text{on the other}.
$$
Write $k$ for the fourth name. If $i$ were spread on
the first side its match with the other side would
produce the pair $ik$ somewhere. This pair is disjoint
from $jl$ and cannot be on the first side either,
since both $ik,ij$ would be nonincident to $l$.
Nor can $i$ be spread on the second side, being
nonincident there to $jl$. Likewise $l$ cannot be
spread on either side.

Apply the nonincidence grid to $l,ij$. Its spread
singleton would have to be $j$. The other possibility
is a spread $jl$ different from $PQ$, since $il$ is
not a cycle edge. Such a $jl$ has a match on the
other side and would give a spread $l$, impossible.
Hence $j$ is spread on the first side and symmetrically
on the second side. Its match gives a spread $ij$
and a spread $jl$. At least one of those is different
from $PQ$. It cannot be spread on its original side
due to the nonincidence there, and spread on the
other side it has a match forcing $i$ or $l$ spread.
This proves the exclusion.

### The unpaired vectors at the boundary

The signed ordinary choices along a chain still have
no vanishing positive combination. Opposite choices
of the same reading are excluded by nesting. In
addition to the four singleton vectors, the four pair
vectors consist of two opposite pairs $\pm v,\pm v'$.
In the sum of choices write the net pair contribution
as $\alpha v+\beta v'$. In each coefficient all its
terms have the same sign, since opposite edges of
the cycle cannot occur on one side and the same edge
cannot be chosen on opposite sides.

If one coefficient is larger in absolute value, its
sign pattern determines all four signs of the pair
contribution. Any chosen pair giving this coefficient
then requires both nonincident singletons on its own
side to cancel the two entries outside it. This is
impossible. If the absolute values are equal and
positive, choose one term for each coefficient.
Two chosen pairs on the same side require their
common nonincident singleton there. Two on opposite
sides must be $ij,jl$ respectively, requiring $l$
on the first side and $i$ on the second, just excluded.
With both coefficients zero only singletons remain,
which cannot cancel.

There is one last adjustment to the six-coordinate
construction. Choose $u$ as before but of sufficiently
small positive norm and then choose $w$ as before.
When a paired five-dimensional face with three readings
$A$ occurs, a six-dimensional face above it might now
be unpaired, contributing a signed ordinary vector $v$.
Normalize the coefficient of the five-dimensional vector
to one. Modulo the span of the three independent vectors
in $A$, cancellation requires $v$ outside this span and
its coefficient is $O(\|u\|)$ by projection onto the
orthogonal line. There are only finitely many possible
sets $A$ and vectors $v$. Thus the contribution from the
two highest dimensions, if in that span, still has
coefficients all of the same strict sign in the basis
of $A$, by continuity at $u=0$. This again requires all
three readings on one side of a proper subface. All
other cases of the construction are unchanged, proving
the result also at $r=3$.
