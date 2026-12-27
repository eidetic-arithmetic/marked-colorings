# Ordinary readings across the last two steps

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The one-step bound](One-Step-Faces.md) ·
[The two path coordinates](Three-Step-Faces.md#two-face-coordinates)

## A necessary contact

In the [actual marked setting](Opposite-Slices.md#two-distances)
suppose
$$
                         q+r=n+1,\qquad q\ge 2r+1 .
$$
Choose **any** shortest four-unit interval, oriented with
both offsets one, and keep the internal hypersimplex and
notation of [one-step faces](One-Step-Faces.md#result).
An ordinary reading means a singleton or pair on the four
residual names at a vertex with every other name correct.

There are two vertices with **the same ordinary reading**
at distance $q-1$ or $q-2$, both in the central band
$|2p-q|\le4$. More precisely they occur on opposite faces
in the [polynomial construction](Four-Step-Faces.md#central-faces-from-scores)
with degrees one through seven, for any choice of its order
alternating between the two pools.

The proof includes an obstruction to using only vertices
without ordinary readings. It uses no strict cross bound
beyond exact antipodes. At an exchange, it compares the
errors on **both** paths simultaneously.

## The exchange test at the last gap

Let $m=n-q=r-1$. The whole central band lies inside
$\max(m,2)\le p\le q-\max(m,2)$, since $q\ge2m+3$
and $m\ge2$. Thus all the band calculations apply. A
state records the residual reading and the erroneous name
if any, using no sign on the error. We keep the internal
antipode $x\mapsto-x$, always carrying the same exterior.
Exact antipodes have positive excess, and across vertices
$x,-y$ for $d(x,y)\le2$ the excess is nonnegative, since
$q-2>m$.

For a step $y=x-i+j$ within the band, the two ordered
states of $x,-x$ cannot reverse at $y,-y$. Indeed if
$x,-y$ have the same state they have zero excess. Taking
the full-ground complement of $-y$ gives a shortest
three-unit interval of length $m+1=r$. Its common lists
are full since $n-r<q$ by [the exterior formula](Signed-Intervals.md#an-additive-array-of-exterior-distances).
In particular the changes on the two steps
$$
                       x\longrightarrow y,\qquad
                      -y\longrightarrow -x
$$
are full and have **distinct** change sets. If $y,-x$
also had identical states, the two change sets would be
equal, since the natural changes are the same and the
same errors modify them.

## Two coordinates where ordinary readings are absent

On faces $G$ with no ordinary readings on either side,
use the [paths, cuts and same-pair tests](Three-Step-Faces.md#antipodal-pairs-on-the-same-path).
These use only exact antipodes and steps. We give two
odd coordinates with no vanishing positive combination
along a nested chain of such faces. Write $F$ for its
largest face. As before an exact pair is same or different
according as its two paths agree or disagree.

Use the [two face coordinates](Three-Step-Faces.md#two-face-coordinates)
with these changes. Index names by distinct integers
$t\in[1,T]$, keeping index zero for a clean empty center.

* In rule 1 keep the first coordinate. For the second,
  for each different pair let $t_0$ be its erroneous
  index on path zero, $e_0$ the leaf indicator there,
  and $t_1$ its erroneous index on path one. Use zero
  for any missing index. Average
  $$
              (2T+2)t_0+(T+1)e_0+t_1
  $$
  with sign positive when the vertex on $G$ is on path
  zero and negative otherwise, counting same pairs as
  zero.
* In rule 2 keep the second coordinate. For the first,
  if both sides have centers and all their centers have
  the very same index, use the difference of mean leaf
  indices on the two sides when each has leaves, keeping
  zero if a side has none.

Suppose there were vanishing. When some pairs are same
and some different the [first-coordinate argument](Three-Step-Faces.md#two-face-coordinates)
is unchanged by assertion A there.

### All pairs different

The first coordinate forces equal path-zero masses, hence
both sides are mixed. The cut argument puts the path-zero
vertices on each side precisely on the layer omitting one
common point $j$. On each side the path-zero vertices
carry one fixed surplus name on $j$. The two conditional
means in the second coordinate give the **same** such
name on both sides, by the coefficient of $t_0$.

At a switch from path zero the path-one error is either
an omission on $j$ or a surplus on the departed point.
The latter can occur only on a side with one free
omission, by the [switch proof](Five-Step-Faces.md#switching-paths-on-a-face).
An omission on $j$ must differ from the path-zero
surplus name since otherwise the moving lists save
nothing, while the reading changes in at least two bits.

First suppose every path-one error is an omission on $j$.
On each side its index $t_1$ is constant by connectedness
and the edge test. Thus the two coefficients in the
second coordinate compare just the two path-zero
leaf means and the two fixed indices $t_1$.

On a switch the two ends cannot both be leaves. They
would use opposite choices of $L,R$ by reversal of
membership on $j$, giving four reading changes with
only two saved on the moving lists. In an exact pair
the ends cannot both be centers. Indeed the two errors
are distinct by equality of the path-zero names and
the preceding switch test, so each cancels a change,
while two centers differ in just two bits. Across a
switch and its opposite these inequalities sum to
equality. There is one leaf per switch and one per
exact pair. In particular the two path-zero ends have
equal leaf indicators. This indicator is constant
throughout both path-zero layers. Indeed adjacent
vertices of the layer omitting $j$ have a common
neighbor containing $j$, and each vertex containing
$j$ has a neighbor omitting it.

So the second coordinate also equates the indices
$t_1$. Across a switch the two path-zero ends now have
the same state, since they have the same mark, membership,
erroneous name and leaf indicator. The two path-one ends
do as well. This is precisely the forbidden reversal.

It remains to check a surplus at a path-one end $y$.
It is a center with offset two, and its side has just
one path-zero vertex $x$, omitting $j$. At $x$ the
reading must be empty. Otherwise the gains from $x$ to
$y$ include $s-1$ natural gains and both $P,Q$, beyond
the capacity $s$ at a path-zero leaf.
Every other path-one vertex on this side is also a
center. In fact $y$ omits a point $i\ne j$, and a
step from $y$ to a leaf would force the leaf omission
on the arriving list of $i$ by the gain capacity $s-1$
and the new leaf name. But the switch to that leaf from
$x$ would not move $i$. In the exact pairs of these
path-one centers the opposite vertices must be leaves:
a surplus center has a different error from an opposite
surplus on $j$, and an omission center on $j$ differs
from the common path-zero name by the switch test.
Thus the two conditional means of $e_0$ are zero and
one, impossible by the coefficient of $e_0$.

### All pairs same

The [center-mass argument](Three-Step-Faces.md#two-face-coordinates)
forces centers on both sides with a single index per
side. Different indices are excluded by the first
coordinate, so the centers share one index. They
cannot face one another. Two leaves cannot face one
another either, since clean triples are excluded by
assertion B there. Thus every pair has one center.

A shared clean empty center is impossible against a
leaf since the leaf error cancels its one reading
change. If a center has a marked point, it is a surplus
on path one and its side is a clique omitting one point
by the [gain argument](Four-Step-Faces.md#a-gain-list-at-a-center).
Both sides must be such cliques since the center name
is the same, so the face is an edge. Across the step
from one center to the leaf, the leaf has the identical
error by comparison with the other center at its exact
antipode. The center surplus becomes an omission on the
arriving point. This requires $s-1$ gains on that list
and a new leaf name, beyond the capacity $s-1$.

We are left with static centers. Every edge from center
to leaf must mark a moving point at the leaf, and so
must its opposite edge with the order reversed. These
two points are the same: the departure on path zero,
the arrival on path one. Denote the point by $j$.
The center and leaf classes are full layers at $j$.
To see this, a leaf with mark $j$ stays a leaf on any
step preserving $j$, and the same applies to the center
opposite it. From one crossing this propagates to all
crossings. For example, orient the membership bit so the
leaf contains $j$, complementing the free sets if needed.
If $x$ is a center, $x-i+j$ a leaf, and $x-c+l$ another
vertex omitting $j$, then $x-c+j$ stays a leaf by
adjacency or equality with $x-i+j$. Thus $x-c+l$ is a
center at a crossing and that crossing again marks $j$.
Use connectedness of the layer.

On each leaf layer the erroneous name is constant. The
two names differ by the forbidden reversal, since the
leaf reading is determined by $j$ and its membership.
The modified first coordinate now has fixed weak sign
along the chain, strict at $F$. This finishes the
two-coordinate proof.

## Forcing the contact

Suppose there is no ordinary match across distance one
or two in the face notation, so no equal ordinary
readings at distances $q-1,q-2$. Use
[the six-coordinate construction](One-Step-Faces.md#six-coordinates)
of one-step faces, with the small perturbation specified
at the end there and the last two coordinates just
proved on faces without ordinary readings. Paired
faces of dimension at most four have no ordinary
readings. In a paired $J(6,3)$ all ordinary readings
occur uniquely and at identical free triples on both
sides, since any match needs distance three.

The [three-exchange boundary argument](One-Step-Faces.md#the-three-exchange-boundary)
also works here. A spread reading cannot occur at all
on the opposite side by the assumption since the
vertices at distance three from a fixed vertex form a
clique. Thus paired faces have no nonincidences by
[the nonincidence grid](One-Step-Faces.md#a-grid-between-nonincident-readings).
The two [opposite nonincidences](One-Step-Faces.md#two-opposite-nonincidences)
are impossible too. In the notation there, the grid
on the first side forces $j$ spread since a spread
$i$ or $jl$ is excluded. On the second side it again
forces $j$ spread. This is impossible. All other
unpaired and at-most-three arguments remain the same.

The remaining check for the six-coordinate argument
is a paired $J(6,3)$ with three ordinary readings.
We must again show that no proper subface on either
side contains all three.

### Two aligned grids

If two ordinary pairs are at distance two on the same
side, the [two interval grids](One-Step-Faces.md#three-readings-on-six-free-points)
have intermediates either clean at the common singleton
or with an omission at $PQ$. The clean reading occurs
at most once on each side. Thus some diagonally opposed
cells across the two grids are both erroneous. As in
that proof both errors cancel changes, since the four
exchanged points all change in this comparison. The
readings are equal so the excess is negative, impossible
at distance $q-1$. Hence two such pairs have complementary
positions.

Take two distinct singletons at positions $x,z$ at
distance two, with readings $a,b$. On either side of
the face each of the four intermediates of this interval
is either clean with reading $ab$ or has a surplus with
reading $a$ or $b$. In fact **each grid consists entirely
of erroneous cells at one fixed reading**. For an
intermediate at $a$ the full step from $x$ gains an
extra name on the list of the other arrival of the
interval. Those gains are common to both cells in that
column, so both cells have reading $a$. Similarly an
intermediate at $b$ gives an entire row at $b$ using
the full step from $z$. The two kinds cannot mix and
at most one cell can be clean, proving the assertion.

The two sides must use different readings on their
grids since equal readings at diagonally opposed
erroneous cells give negative excess as above. Both
singletons must therefore permit a surplus, so they
are $L,R$. Three singleton readings are impossible:
any two not of this form need distance three and a
given position has only one such partner.

This leaves just the case of two singletons and their
union pair. Let $w$ be the position of that pair.
If the two singleton positions are complementary the
assertion is immediate. Otherwise write
$$
                 x=\{t,i_1,i_2\},\qquad
                 z=\{t,j_1,j_2\}
$$
in the free coordinates and let $e$ be the remaining
point. The position $w$ is not in either grid. If it
is adjacent to $x$, consider the side where the grid
uses reading $a$. If $w=x-i_h+e$, compare with the
cell $x-i_h+j_1$. If $w=x-t+j_l$, compare with
$x-i_1+j_l$. These exhaust the nongrid neighbors.
In each case the comparison is an edge avoiding the
cell's surplus on the unused arrival. It requires
$2s$ natural changes, one error correction and one
reading change, impossible. Symmetrically $w$ cannot
be adjacent to $z$. But the only other triples outside
the grid and distinct from $x,z$ are their complements,
each adjacent to the other singleton. Indeed a triple
containing both $t,e$ or neither is adjacent to one
of $x,z$. This finishes the proper-subface check.

The cancellation proof of [six coordinates](One-Step-Faces.md#six-coordinates)
now applies, a contradiction by Borsuk–Ulam. This proves
the necessary contact.

## A smaller restriction on the two sides

Independently of the no-contact assumption, a paired
face of dimension at most four has at most two ordinary
readings, and two must be incident. For either of two
different singletons or two different pairs, the
positions realizing them are at distance two within
each side. Parameterize the face by pairs in a four-
or five-point set, using the same pairs for the opposite
side via the antipode. The four intermediates between
disjoint pairs are the edges of a four-cycle on those
four points. Two such cycles on at most five points
share an edge, since on three common points each uses
at least two pairs. At that edge the two intermediate
vertices are exact antipodes. Each error there cancels
a list change, two errors are distinct since they have
the same orientation, and the reading distance is at
most the number of errors, as in
[the interval grids](One-Step-Faces.md#three-readings-on-six-free-points).
This contradicts positive excess.
