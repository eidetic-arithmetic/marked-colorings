# A negative excess within two of the three-unit distance

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Three-step faces](Three-Step-Faces.md) ·
[Arrays at three units](Signed-Intervals.md#an-additive-array-of-exterior-distances)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
the first three- and four-unit distances satisfy
$$
                            q+r\le n+2.
$$
This uses the same sphere and the same number of coordinates
as [three-step faces](Three-Step-Faces.md). We allow the
distance comparisons across the faces to fail at diameter
three. Each failure produces a shortest three-unit interval,
whose two saturated arrays supply information on the rest
of the face.

Assume $m=n-q$, $r-m=3$ since larger gaps have been excluded.
We have $r\ge4$, $q\ge2r-1$. Use the [same notation and
construction](Three-Step-Faces.md#result) with $S^6$.
All faces used have dimension at most six and diameter at
most three. They lie in the band since $|2p-q|\le4$,
$q\ge2m+5$ and $q\ge7$, giving both pools size at least two
and at least four moves in the larger pool. These are enough
for all the band facts used there. The within-face bound
$E\le2$ holds. For $x,y$ on a face the cross comparison
between $x$ and $-y$ gives $E\ge1$ if $d(x,y)\le2$.

Say a reading is present on a side if some **ordinary clean**
vertex there has that reading. Call a face paired if the
sets of readings present on the two sides are identical,
allowing two empty sets.

## Choosing unpaired readings

For each face that is not paired choose a reading present
on only one side, using the same choice on opposite faces.
In the first four coordinates use its [ordinary
vector](Three-Step-Faces.md#four-ordinary-coordinates)
with positive sign on the side of occurrence and negative on
the other. Use zero in the last two coordinates. On paired
faces use only the last two, specified below. Extend oddly
and linearly over the barycentric subdivision as before.

By Borsuk–Ulam we have a nested chain with positive weights
and vanishing sum. The first four coordinates force **every
face of the chain to be paired**. In fact two readings
chosen on opposite sides anywhere along the chain cannot be
equal, since the later choice had to be absent on the other
side. On the same side they have Hamming diameter at most two
by the bound in the largest face. Thus the ordinary vector
argument applies to all the choices at once.

Write $F$ for the largest face of the chain. A reading
present on both sides of a face gives $x,-y$ with identical
ordinary clean readings, hence zero excess across the faces
and $d(x,y)=3$. In particular the face varies on six or
seven points, with both the numbers of free presences and
free absences at least three. On either side all occurrences
of this reading form a clique of size at most four. Indeed
the vertices at distance three from any fixed vertex in
$J(6,3)$, $J(7,3)$ or $J(7,4)$ form such a clique.

## The two arrays at a match

Take $x,-y$ as above on a paired face, writing the palettes
on internal choices with the fixed exterior $K$ understood.
There are three points $i$ present at $x$ and absent at $y$,
and three points $j$ absent at $x$ and present at $y$.
In particular the nine exchanges $-i+j$ apply on both
sides at $x,-y$. Write $N_{ij}$ for the union of the two
natural point lists of these points.

The full-ground complement of $-y$ has internal choice $y$
and complementary exterior. Together with $x$ it gives a
pair at distance $m+3=r$ with excess three. In any such
pair the [common lists](Signed-Intervals.md#an-additive-array-of-exterior-distances)
are all full. Indeed a short one would give excess at
least four at distance $n-r<q$ by (1) there.
Consequently the change sets from $x,-y$ in each of the
nine cells are
$$
             W_{ij}\sqcup\{\lambda\},\qquad
             W_{ij}\sqcup\{\mu\},\qquad |W_{ij}|=2s ,
$$
for distinct fixed names $\lambda,\mu$. This is the
[full-list formula](Signed-Intervals.md#rigidity-on-all-proper-intermediates)
after complementing the second endpoint back. Both extra
names are gains for a singleton reading and losses for a
pair. Every change occurs among the discrepancies of the
three-unit endpoints, so a point-list name used here must
belong to one of the six moving points. Both new vertices
have the same offset, opposite to the starting offset
under $z\mapsto1-z$.

We show that the matched reading must be $PQ$ and describe
its nine neighbors. Here and below $P,Q$ abbreviate the
two residual names $P_0,Q_0$.

* If both extra names are among the four residual names,
  the two neighbors in a cell have the same errors, since
  their natural changes are $N_{ij}$. Any one error at
  these offsets determines the reading uniquely. For a
  static error only the centers are possible, distinguished
  by offset and orientation. For a list error the offset
  and orientation give the size of the reading. Size zero
  or two specifies the center, and at size one or three
  the point and its membership determine the leaf.
  This contradicts the two distinct extra changes. So
  both neighbors are clean in every cell, forcing
  $W_{ij}=N_{ij}$. Each side has nine ordinary clean
  occurrences of a single reading, impossible on a paired
  face by the clique bound.
* If one extra is residual and one outside the four names,
  consider cells where the latter is not in $N_{ij}$.
  There are at least six. It uses the sole error there,
  so $W_{ij}=N_{ij}$, giving at least six occurrences of
  the same ordinary clean reading on the residual side.
  Again this is impossible.
* Suppose both extras are outside the four names. They
  must belong to exactly the same cells $N_{ij}$. In a
  cell containing just one, the other side would have
  both a missing natural change and an extraneous change.
  Thus either both are static or both belong to the same
  point list.

In the static case $W_{ij}=N_{ij}$ throughout, so the
reading is unchanged at a static error, forcing $PQ$.
On each side all nine neighbors have the same static
omission, with **different** names on the two sides.

In the point-list case let $c$ be the common point.
Off its row or column again $W_{ij}=N_{ij}$ and the extra
change alone is the error. In its row or column each
neighbor misses the natural change on the other extra
name. This is the sole error, so the remaining two
changes in $W_{ij}$ beyond $N_{ij}\setminus\{\lambda,\mu\}$
are residual. For a singleton reading, $c$ is an arriving
point. Off the column the reading is a singleton leaf
with a surplus on $c$. In the column it would be a
triple leaf obtained by two gains and with an omission on
$c$. This is impossible: changing the membership of $c$
interchanges which of $L,R$ occurs at a leaf by
[the orientation rule](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces).
For a pair reading, $c$ is a departing point. Off the
row the reading is $PQ$ with an omission on $c$, in the
row it is empty with a surplus on $c$.

## Path switches on a paired face

Thus the only additional clean vertices relative to
[the two-path argument](Three-Step-Faces.md#the-other-clean-vertices)
have reading $PQ$. Treat them as centers of path one. In
the static case of the last section such a vertex has no
switching step. In the point-list case any switch at it
must depart by $c$, so we may mark it at $c$ for the
purpose of the cut argument.

To verify this, the only steps not already described use
one seventh point. From $x$ consider an extra step $-i+j$
which does not depart by $c$ in the point-list case.
If $j$ is extra, compare its result with a known neighbor
using the same departure. If $i$ is extra, compare with
a known neighbor using the same arrival and choosing the
departure different from $c$. In each case the known
neighbor is on path one with either a static error or an
omission on the unmoved $c$. It cannot switch on this
comparison. Indeed a clean empty vertex cannot switch,
and switches between erroneous vertices require moving
marks on both ends. The same verification applies in
the static case without conditions on $c$. Finally on a
switch departing by $c$, the path-zero end must mark a
moving point. Otherwise the full $2s$ natural changes
and the change of at least two residual bits already
exceed capacity.

The [cut argument](Five-Step-Faces.md#switching-paths-on-a-face)
therefore applies with these marks. In the presence of
any matched clean $PQ$ the two sides are either both
mixed or both pure on path one. Indeed a match of
point-list type gives mixed sides by its nine neighbors.
A match of static type gives static vertices on both
sides, impossible in a mixed face since all vertices
there must mark a switch. In particular both types
cannot occur together.

## Pure sides in the presence of a match

In this case the sides are pure on path one and each has
static centers. No center with a list error occurs. As in
[the same-pair test](Three-Step-Faces.md#antipodal-pairs-on-the-same-path)
it would have to be a surplus at offset two. Here a clean
$PQ$ opposite a marked center would only decrease the
excess, so does not affect that test. A step avoiding
the absent mark is possible and would force an omission
at a center, a contradiction.

There is a unique static index on each side and there are
no clean triples. Indeed after removing the clique of
clean $PQ$ vertices on that side any two remaining vertices
can still be joined by a geodesic. At distance two the
four first steps include nonadjacent vertices, so one
survives, and at distance three use the same observation
among the nine first steps and continue. From a static
vertex along such a geodesic every error is the original
one or is on a point already moved. Thus one cannot reach
a different static error, or a first clean triple since
its neighbor would have to mark the final step.
The static indices on opposite sides are distinct by the
array calculation.

## Finishing with two coordinates

On paired faces use the [two face coordinates](Three-Step-Faces.md#two-face-coordinates)
with one convention. On pure faces in the presence of a match
assign the unique static index of each side to its clean
$PQ$ centers as well. This is consistent under inclusion
of paired faces in this case, since every paired subface
with a clean $PQ$ also has actual static centers.

We check the vanishing argument on the chain. If $F$ has
both same and different pairs, it contains no match by the
cut argument and the analysis of matches. Hence assertion
A of [the same-pair test](Three-Step-Faces.md#antipodal-pairs-on-the-same-path)
and the first-coordinate contradiction apply directly.
They use only exact antipodes and single steps.

If all pairs are different the first coordinate forces
both sides mixed. The two path-zero layers omit the same
free point, and each has a single erroneous index and
at most two readings by the cut argument. The conditional
means as in the [two-coordinate proof](Three-Step-Faces.md#two-face-coordinates)
force identical indices and a common reading. If the
diameter is below three, positive cross excess is already
a contradiction. Otherwise both path-zero layers have at
least ten vertices. A shared reading with that identical
error must occur only across distance three in the face,
since closer pairs have positive cross excess. Thus this
reading has at most four occurrences on either side by
the clique bound. But the only other possible reading
is the same on both sides since the marked point is the
same and absent. This other reading would now have at
least six occurrences on both sides, impossible.

If all pairs are same and $F$ has a match, its static
indices are distinct. Along all paired subfaces with
centers on both sides the first coordinate has their
fixed strict order, and elsewhere vanishes. This excludes
vanishing since $F$ itself has centers on both sides.

Finally let all pairs be same and $F$ have no match, hence
no ordinary clean vertices. Assertion B and the
[pure-path argument](Three-Step-Faces.md#two-face-coordinates)
use only exact antipodes and steps until the final
comparison. Thus there are centers on both sides with
constant and identical indices. Again only diameter three
needs checking. The same index gives equal readings and
identical errors across the centers, hence at most four
centers per side by the clique bound. Yet every exact
pair has at least one center. Indeed a clean triple
would exclude all centers from its side by B, and two
erroneous leaves cannot be paired. This is impossible
on a face with at least twenty vertices. The contradiction
proves the result.
