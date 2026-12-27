# A negative excess within three of the three-unit distance

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Four-step faces](Four-Step-Faces.md) ·
[Switches between paths](Five-Step-Faces.md#switching-paths-on-a-face)

## Result

For every saving in the [actual marked setting](Opposite-Slices.md#two-distances)
and every complementary monotone extension, the first distances
with excess at least three and four satisfy
$$
                            q+r\le n+3.
$$
We use four coordinates on ordinary clean vertices. On the
rest, two coordinates suffice by making a choice on each
face according to **which antipodal pairs it contains**.

Suppose $m=n-q$ and $r-m\ge4$. Then $r\ge5$, $q\ge2r-1$.
Use the [internal hypersimplex and paths](Five-Step-Faces.md#result)
with $b=\max(2,m)$ and band $b\le p\le q-b$. All the error
calculations there apply, since $m<r$ gives the full lists,
both point pools have size at least two, and $q\ge9$ gives
more than two moves towards the middle for the two-error
exclusion. As before the antipode complements the internal
$q$-set, keeping $K$ fixed.

By [polynomial scores](Four-Step-Faces.md#central-faces-from-scores)
there is an antipodal map from $S^6$ into faces of Johnson
diameter at most three whose vertices satisfy $|2p-q|\le4$.
Indeed use degrees one through seven, hence at most seven
tied points and at most four runs. These faces lie inside the
band. Within each face $E\le2$, and between every vertex of
the face and every vertex of its opposite $E\ge1$ since the
distances are at least $q-3>n-r$.

At the centers of faces we will give an odd vector in six
real coordinates, extended linearly on the barycentric
subdivision. On unused faces take zero. By Borsuk–Ulam a
positive combination of the vectors along a nested chain of
faces vanishes. Write $F$ for the largest face in the chain.

## Four ordinary coordinates

At a clean vertex in the band the offset is $z=|H|-1$.
Call it ordinary clean when $H$ is a singleton or a pair.
The pairs $\{L,P_0\}$ and $\{R,Q_0\}$ are impossible at such
a vertex by minimality of $q$, comparing with the opposite
endpoint. Thus the allowed pairs are edges of a four-cycle.
On the four residual names assign vectors
$$
          v_i=e_i,\qquad v_{ij}=e_i+e_j-e_k-e_l
                  \quad(\{k,l\}\text{ complementary to }\{i,j\}).
$$
Use these at ordinary clean vertices, zero elsewhere. On
each face use the average minus the average on its opposite.
Consequently the two weighted sums on $F,-F$ agree, with
strictly positive weights on all vertices.

On a single face the ordinary clean readings have Hamming
diameter two at most. Pairs used are mutually intersecting
and every singleton used belongs to every pair used. Thus
either there are only singletons, or one pair, or two pairs
with a common point. In the first case any nonempty sum has
nonnegative entries, some positive. In the second the signs
are positive on the pair and negative elsewhere. In the
third the sign at the common point is positive and the sign
at its opposite in the cycle negative. Two equal nonempty
sums therefore share a reading. Indeed the case of only
singletons is immediate, and in the third case any pair
family disjoint from the two indicated edges would miss
their common point, giving a negative entry there. A shared
ordinary clean reading across the faces gives $E=0$.
Thus there are **no ordinary clean vertices** on either side.

## The other clean vertices

Write $P,Q$ for $P_0,Q_0$, and omit braces in the readings.
The vertices with errors are on paths zero and one
$$
                 L,\ \varnothing,\ R
                 \qquad\text{and}\qquad
                 LPQ,\ PQ,\ RPQ .
$$
The [leaf test](Ten-Coordinates.md#which-errors-can-occur-at-a-leaf)
makes every erroneous leaf a list surplus on path zero or
a list omission on path one. The marked point and its
membership determine which leaf can occur on a given path.
In fact the remaining clean vertices also lie on these paths.

* A clean empty reading has offset $-1$. At every band
  neighbor the loss bound forces a surplus on the departed
  list. The neighbor cannot have offset two. Indeed make
  a second move from the clean vertex with the same departure
  and a different arrival, in the band. Between the two
  neighbors a full list of $s$ names is gained, impossible
  from offset two. Such a second arrival exists since each
  point pool has size at least two. Thus every neighbor
  stays on path zero.
* A clean triple has offset two. At each band neighbor the
  gain bound forces an omission on the arriving list and all
  $s-1$ gains are used there. The new reading is a subset
  of the old and must contain $PQ$, since an omission is
  impossible on path zero. Thus the triple is $LPQ$ or
  $RPQ$, and every neighbor stays on path one. A clean
  four-set is impossible by the same gain bound.

It follows that a step switching paths still requires errors
marking moving points at both ends. In particular the
[cut argument](Five-Step-Faces.md#switching-paths-on-a-face)
applies without change when both faces are mixed. A path-zero
vertex in a mixed face is always a list surplus. Indeed
in the cut argument it has a step switching paths, also
when the face is a clique. Every path-one vertex in a
mixed face likewise bears a list error.

## Antipodal pairs on the same path

Call a pair of exact antipodes **same** if they use the same
path, **different** otherwise. At a same pair a marked center
must face a leaf with the very same error. This follows by
the [list-change count](Ten-Coordinates.md#when-one-path-occurs),
also against clean vertices since a list error cancels a
change and the center differs from a leaf in only one bit.
So a marked center in such a pair can occur only on path one
as a surplus at offset two. Two erroneous leaves are
impossible in a same pair by the same count.

Here are two facts governing subfaces of $F$.

**A.** If both same and different pairs occur, there is no
subface having only same pairs and having centers on both
sides.

Indeed, the two faces cannot both be mixed since the cut
argument would give only different pairs. Exactly one face
is mixed. Its side of a same pair is a marked vertex. If
this vertex is a center $x$, it is on path one with a surplus
on an absent point $j$. Write the mixed face as $J(k,a)$.
When $k-a\ge2$ every switch marks the arriving point at
both ends, going from path zero to path one, by the cut
argument. This is impossible at $x$ since $j$ is absent.

So the mixed face is a clique omitting one free point, and
$x$ omits $j$. There can be no path-one leaf $y$ in it.
For on the step from $x$ to $y$ the new leaf name must be
gained within the gain capacity $s-1$, forcing the leaf
omission on the arriving list of $j$. But a switch from a
path-zero vertex to $y$ must mark a moving point at $y$,
and cannot move $j$ since only $x$ omits $j$. Consequently
every same pair has its center on the mixed side only.
This proves A.

**B.** On a face with only same pairs the two opposite faces
use one common path. If a side contains a clean triple it
has no centers. If both sides have no centers the face is
a single vertex.

The common path assertion again follows by excluding two
mixed faces. A clean triple cannot coexist with a center
having a static error. On a geodesic towards the clean
triple from that center, before the first clean vertex
every error is static or on a point already exchanged,
by the [edge test](Five-Step-Faces.md#switching-paths-on-a-face).
But the step to the first clean triple requires an error
on a moving point. Nor can a marked center coexist with a
clean triple. At this center a move avoiding its absent mark
would force an omission on the arriving list with no new
reading name gained, making another center, impossible for
an omission in a same pair. Thus the face is a clique if
it has a second vertex. A clean triple cannot neighbor this
center since every neighbor of a clean triple has an omission.

If both sides have only leaves, each pair needs a clean
triple. Along any edge and its opposite, the two clean
triples must be at opposite ends, since clean triples cannot
be adjacent. Say $x$ and $-\!y$ are clean, with $y=x-i+j$.
The leaves $y$ and $-\!x$ then both have omissions on $j$,
so have the same reading. But on each edge the leaf
reading agrees with the clean triple there, by containment.
The exact pairs now have equal readings, impossible with a
list error opposite a clean vertex. This proves B.

## Two face coordinates

Use these only on faces $G$ where neither $G$ nor $-G$
contains an ordinary clean vertex. Use zero otherwise.
For a pair at $x\in G$, all signed comparisons below are
taken from $G$ towards $-G$. Enumerate the names by distinct
positive integers $t$, reserving zero for a clean empty
center.

1. If any different pair occurs, take for the first coordinate
   the average of $[x\text{ on path zero}]-[-x\text{ on path zero}]$.
   For the second use the difference of averages of $3t+u$
   at erroneous path-zero vertices, using zero elsewhere,
   with $u=-1,0,1$ in path order.
2. If all pairs are same, use zero for the first coordinate
   unless each side contains a center. In that case use the
   difference of mean indices **among centers** on the two
   sides. For the second coordinate use the difference of
   center proportions. There is one exception. When neither
   side has a center, B gives a single pair of leaves with
   at least one clean triple. Use $+1$ if the first leaf
   alone has an error and $-1$ if the second alone does.
   For two clean triples give $+1$ to the $LPQ$ side and
   $-1$ to the other, since the readings are distinct.

If $F$ contains both kinds of pairs, all different pairs
point the same way since just one face is mixed. By A the
first coordinate has constant weak sign throughout the
chain, strict at $F$. This contradicts vanishing.

If $F$ has only different pairs, so does each subface.
The first coordinate forces both paths on each side. By
the cut argument the path-zero vertices are erroneous and
use a single index on each side, and on each side they
contain at most one kind of leaf. As in that argument,
equal path masses and equal conditional means of $3t+u$
force a shared index and reading, impossible.

Finally let all pairs of $F$ be same. If just one side
contains centers, the second coordinate always points
towards it. Indeed in the exception in rule 2 only the
side without centers can contain a clean triple by B.
If neither side contains centers, B and rule 2 are already
a contradiction. Hence both contain centers, no exception
can apply by B, and their weighted center masses agree.
Thus either neither side has leaves or both do.

On each side the center index is constant. Static errors
have a single index there by geodesic propagation, which
also rules out coexistence with a clean empty center since
its neighbors mark the moving departure. A marked center
requires a leaf on the opposite side and hence a leaf on
its own side. By B there are no clean triples in this case,
so the [gain-list argument](Four-Step-Faces.md#a-gain-list-at-a-center)
shows that the marked center is the only center on that
side. This proves constancy. The first coordinate now has
constant weak sign, strict at $F$ unless the two center
indices coincide. Coincidence would give a shared reading
and identical errors across the faces, contradicting
positive excess. This proves the bound.
