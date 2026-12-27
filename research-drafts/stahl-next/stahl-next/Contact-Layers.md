# The two lower coordinates with all contacts allowed

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Paired contacts](Paired-Contacts.md) ·
[Previous assignment](Adjacent-Ordinary.md#assignment-through-dimension-four)

## Result

Assume $q+r=n+1$ in the [actual marked setting](Opposite-Slices.md#two-distances)
and use any shortest four-unit interval oriented as
in [the band theorem](All-Band-Contacts.md#result).
In the central band $|2p-q|\le4$, consider all paired
faces of dimension at most four, except those of
dimension four whose entire ordinary set is a single
member of $\{L,R,PQ\}$. There is an odd assignment of **two real
coordinates** on these faces for which no positive sum
along a nested chain vanishes. No exclusion of ordinary
contacts is required.

We keep the [previous assignment](Adjacent-Ordinary.md#assignment-through-dimension-four)
on faces without contacts. All changes concern faces
with a contact. As before, an ordinary reading is a
clean singleton or pair, and paired means the same set
of ordinary readings occurs on both sides. Call a
reading outside if ordinary and different from
$L,R,PQ$. When there are two ordinary readings they
are incident and at least one is outside. We use these
facts from [paired contacts](Paired-Contacts.md#result).

* No exact pair on a paired face has two ordinary members.
* In a contact $x\to y$ both targets $y,-x$ have errors
  of the same type and different names. At each contact
  reading the erroneous names are [fixed on their respective
  sides](Paired-Contacts.md#the-erroneous-names-agree-across-contacts).
  At a singleton contact both targets have a triple with
  an omission on the arrival. At a pair contact both
  have the empty reading with a surplus on the departure,
  or both have static omissions at $PQ$.

A mark means a point-list error. We use the
[two paths](Three-Step-Faces.md#the-other-clean-vertices)
and their exact-pair and step tests. The additional
erroneous singleton of [the narrow bands](All-Band-Contacts.md#separation-across-an-exceptional-vertex)
is absent from all the faces in question.

## Only one contact reading

Suppose $x\to y$ at a singleton and $z\to w$ at a pair.
Use the side of free rank two when the diameter is two.
On a clique the argument below only needs that distinct
positions are adjacent. Denote the arrival at the
singleton contact by $j$, so $y,-x$ have omissions
on $j$ at a triple. We have $j\notin z$, since otherwise $y,z$
are adjacent or equal with the omission on an unmoved
point and distinct readings.

If the pair contact is moving, denote its departure
by $k$. Likewise $k\notin x$,
since otherwise $x,z$ intersect at $k$, and on the
opposite side a triple with an omission would neighbor
an empty reading with a fixed surplus. Thus $k\notin y$
as well, since $k\ne j$. Compare $y,-z$. Both errors
are on points with unchanged memberships and the
readings differ by three bits, giving excess five
below distance $q$.

If the pair contact is static, $z$ too must be disjoint
from $x$. Indeed the two errors at $-x,-z$ are off the
step because $j\notin z$. In particular we are on
five points, with $z$ the pair outside $x+j$. Write
$x=ci$, $y=cj$, with these letters denoting points.
The neighbor $w$ of $z$ adds one of $c,i,j$. Adding
$j$ would make $y,w$ neighbors with both errors off
the step. Adding $c$ or $i$ makes $x,w$ neighbors,
and $-x,-w$ differ in reading with a fixed omission.
This proves that there is just one contact reading
whenever there is a contact.

## A static contact precludes a second ordinary reading

Suppose the two ordinary readings are $PQ$ and an
outside singleton $A$, and $z\to w$ is static at $PQ$.
Take $x,-y$ at $A$. They do not give a contact, so
$x,y$ are disjoint pairs in free pair notation.
Here $w$ must be disjoint from $x$ and $z$ from $y$ by
the step bound against the static omissions. Thus up to
permutation, on the side of free rank two,
$$
                   x=12,\quad y=34,\quad z=15,\quad w=35 .
$$
Consider $b=13$. It cannot be ordinary $A$ since
$-y$ reads $A$. Nor can it be ordinary $PQ$ since
$b\to w$ would require a static target $-b$ next to
$-y$. So $b$ has a mark moving on the step from $x$,
since $A$ is outside. But $2,3$ both keep their
membership between $b$ and $w$, leaving two different
errors off that step.

## A face with an outside reading

We prove the following for a face with an outside
reading and a contact.

1. All nonordinary vertices are marked. The marks are
   all on the same point $j$. On **both** sides the
   marks at vertices omitting $j$ are on path zero,
   those at vertices containing $j$ on path one.
2. At least one of the two layers containing the
   ordinary ends of contacts, on the two respective
   sides, is entirely ordinary. The opposite layer
   on each side is entirely marked.

Here a layer consists of all vertices on its side with
the specified membership of $j$.

### Getting marks everywhere

Take an outside reading $A$ at $x$. If there is no
second ordinary reading $B$, or its occurrences form
a clique on this side, use [the geodesic argument](Adjacent-Ordinary.md#an-ordinary-reading-outside-the-paths)
from $A$. Indeed a nonordinary neighbor must mark
a moving point. For a vertex at distance two choose
a path avoiding $B$ in the middle. The last step
cannot use the first mark, so cannot reach a clean
empty or triple or a static error. In particular this
applies if $B$ has no contact, since its positions
are then at distance two from a fixed opposite position.

Otherwise let $p$ be a nonordinary vertex without a
mark. Necessarily $p$ is at distance two from $x$
and all four intermediates read ordinary $B$. A clean
empty or triple cannot neighbor one of them, so $p$
has a static error at $B=PQ$.
Use pairs as indices for the free choices, taking
missing pairs if the side has rank three. Let $-y$
read $A$, and $-w$ read $B$. At least two of the four
intermediate pairs are neighbors of $w$, since they
are the edges of a four-cycle on four of at most five
points, and $w$ is not one of them. Each gives a
contact to $w$. Thus $w$ reads the empty set with a
surplus on the common departure by the exclusion of
static contacts. In particular $w$ is at distance two
from the static error at $p$.

Write $x=ab,p=cd$ in pair indices. Hence $w=ae$
up to symmetry, with a fifth point $e$, since $w$
is disjoint from $p$ and cannot be $x$. The contacts
from $ac,ad$ to $w$ need the same departure, so this
side uses **missing** pairs, and the departure is $e$.
The pair $y$ is disjoint from $x$ since $A$ has no
contact. If $y=p$, the opposite of $ac$ has an empty
reading with a surplus on $e$ next to $-y$ at $A$,
impossible since $e$ stays fixed. Thus $y=ce$ up to
symmetry. It is adjacent both to $p$ and to $w$, and
it is nonordinary by the ordinary $-y$. Its path must
agree with $p$ by the static error there and with $w$
by the unmoved mark $e$ there. The paths differ.
This proves the mark assertion.

### The two layers in diameter two

For diameter two use the
[binary orientation argument](Adjacent-Ordinary.md#an-ordinary-reading-outside-the-paths).
We recall exactly what is used. Each exact pair has a
mark by the preceding paragraph and the ordinary-pair
exclusion. If both members are marked their paths differ:
a same pair would have a surplus center opposite a leaf,
and a step avoiding the surplus forces a center omission
opposite a vertex still on path one. The argument in the
link uses only these marks, two free absences, adjacency
and exact antipodes. Assign the marked paths their values
and use the complementary value at an ordinary vertex.
At a change of value every mark at its ends moves. The
same-reading exception on a step to an ordinary $PQ,L,R$
is excluded in the linked argument by the opposite
marks and the excess bound at $q-1$. None of these
steps uses the absence of contacts.

At a contact the value changes, since the two targets
mark the same path. Thus the layer propagation there
gives one point $j$ carrying every mark. The two
contact targets are either omissions on a present
point on path one or surpluses on an absent point
on path zero. This gives the asserted orientation
of the layers.

On each side let $N$ be the layer of its ordinary
ends of contacts and $M$ the other layer. For a
singleton contact $N$ omits $j$. No mark in $N$
can have an ordinary reading in use. Indeed its path
is zero, so this would require the contact singleton
to be $L$ or $R$. But the triple at a target contains
that singleton, and the opposite membership on $j$
forces the other leaf name. For a pair contact $N$
contains $j$, so a mark there can have an ordinary
reading in use only if the contact pair is $PQ$.
Outside this exception, connectedness makes $N$
entirely ordinary on each side: a step in the layer
from an ordinary vertex to a mark would need an
unchanged reading. Then $M$ must be entirely marked
by the ordinary-pair exclusion.

For a contact at $PQ$, the outside singleton $A$ is
also present on both sides. The layer $M$ omits $j$
and is entirely marked, since no erroneous path-zero
reading could equal either ordinary reading. Thus
$A$ occurs in $N$ on each side. On the side of free
rank two $N$ is a clique, all ordinary by adjacency
to $A$ with $j$ fixed. This proves both assertions
in diameter two.

### A single ordinary reading on a clique

On a clique with a contact there is just one ordinary
reading, since a second would give another contact
reading. For a singleton contact at $a$ take free rank
one. Write $x\to y$ for a contact adding $j$.
Every other position $b\ne y$ is a neighbor of $y$
across $j$. We show that it is ordinary at $a$.
The gain list at $-y$ on adding $j$ misses the name
omitted at $-x$, so $-b$ has this same omission.
Consequently a nonordinary $b$ must be on path zero:
on path one it cannot face an omission at a center,
and against an omitted leaf the only remaining
possibility is a surplus center at $b$, which would
need reading $PQ$ at a neighbor of a singleton.
In this last case the mark is $j$, fixed from $x$
to $b$, so the two readings would have to agree.
Here and below clean empty and triple vertices are
excluded by the ordinary neighbor, and a static center
at $b$ cannot neighbor a clean singleton.

A switch from such a path-zero $b$ to $y$ must mark
the absent $j$ at $b$, since its error is a surplus.
Thus its reading must equal $a$ by adjacency to $x$.
The opposite leaf orientation on $j$ at $y$ is
impossible. This proves the assertion, also for
$a=L,R$.

For a pair contact outside $PQ$, take the side with
one free absence, $y$ omitting the departure $j$.
For $b\ne x,y$ the loss list at $-y$ misses the name
surplus at $-x$, so $-b$ also has that surplus.
Its reading is empty. Indeed it cannot gain a residual
bit since it gains the entire arriving list at capacity
$s$, and the original pair differs from $PQ$.
A nonordinary $b$ must be on path one by the
exact-pair test. Its reading cannot be $PQ$ since
the gain capacity at $x$ is $s$: to gain a residual
bit it would need an omission on the arrival, which
would have to move again on the switch to $y$.
The same reasoning applies to a triple. Indeed the
arrival between $x,b$ is the point omitted at $x$,
different from the points moving on $b\to y$.
Thus $b$ is ordinary. In both clique arguments
all exact pairs now consist of one ordinary vertex
and one contact target, so the asserted layers hold.

## One ordinary reading on the paths

For these faces we need only dimension at most three.
They are cliques or the middle square face $J(4,2)$
with six positions.

### A singleton

The singleton argument on a clique actually proves
that from any contact $x\to y$ adding $j$, **every**
$b$ joined to $y$ by adding $j$ is also ordinary.
Indeed $b$ equals $x$ or is adjacent to $x$ with $j$
unchanged, which is all that was used. Apply this
on both sides. All crossing edges are then contacts,
since the bipartite graph between layers with just
the crossing edges is connected: two neighbors in
either layer have a common crossing neighbor, and
each layer is connected. Thus every exact pair
contains an ordinary member.

### The pair $PQ$ with a moving error

Call the common departure $1$. Denote the fixed surplus
names at $y,-x$ for $x\to y$ by $b,c$, respectively.
On each side call the layer missing $1$ the lower
layer, and the other the upper layer. We claim the
following.

* Each lower vertex has a path-zero surplus on $1$,
  of $b$ on the first side and $c$ on the second.
* Each upper vertex is ordinary or has reading $PQ$
  with an omission on $1$.

First note that at any lower neighbor of $x$ the
loss list from $x$ excludes $b$, so the neighbor
has this surplus. A leaf $L$ or $R$ would differ
from $PQ$ by three bits. Reading $PQ$ with the
surplus would differ from the empty reading at
$y$ in two bits off the moving lists, since any two
lower neighbors are adjacent with $1$ fixed.
Thus every lower neighbor reads the empty set.
The same is true from $-y$ on the second side.

On a clique take the first side of free rank one.
This proves the assertion on all lower vertices
and on the unique upper vertex $x$ there. The
opposite of a lower vertex at the empty reading
with a surplus is either ordinary or on path one.
In the latter case it cannot have a static error:
on the second side it neighbors the lower $-x$.
The mark must move on the switch to $-x$, and
the exact pair with an empty reading rules out a
surplus at $PQ$. A triple would have to omit on
$1$ by the switch, yet the step from the upper
ordinary $-y$ keeps $1$ fixed. So only an omission
at $PQ$ remains, necessarily on $1$ by the exact
pair. This settles the clique case.

On $J(4,2)$ put $x=12,y=23$. We have just proved
the lower statements at
$$
                  23,24 \quad\text{and}\quad -12,-13.
$$
They have empty readings. At $13$ the upper
statement follows as in the clique case: it
neighbors the lower $23$ and the ordinary upper
$12$, and faces the empty reading. The same applies
to $-24$.

It remains to check $14,-14$, and symmetrically
$-34,34$. The vertex $-14$ neighbors $-12,-13$
with mark $1$ fixed, so stays on path zero. It
cannot be clean empty, whose neighbors must mark
their step. If the error differs from $c$ it must
be on $4$, the only point moving on both steps.
But $-14$ also neighbors $-24$ on the other path
or at ordinary $PQ$. In the first case the switch
does not move $4$. In the second case the reading
change against a clean vertex requires the mark to
move too. Thus $-14$ has the asserted surplus.

At $14$, if nonordinary, we have a path-one error
by the exact pair and the ordinary neighbor $12$.
The switch to $24$ requires the mark on $1$ or $2$.
On $2$ it would be a surplus at $PQ$ with offset
two, requiring an omission on $3$ on the step to
$13$, already excluded. On $1$ the reading agrees
with $12$, proving the claim.

### The pair $PQ$ with static errors

Let $x\to y$ have static omissions of $b,c$ at
$y,-x$, respectively. We claim all vertices are
on path one, counting ordinary $PQ$ as a center.
A switch from a static target to path zero is
impossible. Thus only the position $p$ complementary
to $y$ in a $J(4,2)$ could use path zero on the
first side. Take $x=12$, $y=13$, $p=24$. At $p$
this requires an empty reading with a surplus on
$1$ by the step from ordinary $x$. Consequently the
loss list on $1$ from $x$ misses the surplus name.
The vertex $23$ also has this surplus. It must be
on path one by adjacency to $y$, yet cannot switch
to $p$ since the mark stays fixed. This proves
the claim on both sides.

There are no clean triples since each vertex is
adjacent to an ordinary or a static vertex, apart
from those vertices themselves. A center with a
list error cannot face an ordinary vertex by the
exact-pair test. Against an error on path one
it would have to be a surplus at offset two.
A step avoiding its mark would force a center
omission, impossible for the same reason. Such a
step exists on $J(4,2)$. On a clique with such a
surplus there can be no leaf on the same side.
Indeed every step must add the point of the surplus,
and the [gain list](Four-Step-Faces.md#a-gain-list-at-a-center)
for this arrival is already exhausted by the step to
the static center on this side. This excludes any
new leaf name.

Finally, all static centers on each side have the
index indicated by its contact target, with only
the following exception. Another static center with
a different name on the first side must be the
complementary position $p$ to $y$ in $J(4,2)$.
Every intermediate between $p,y$ then reads ordinary
$PQ$: a static error cannot agree with both static
names, and a moving error cannot mark both steps.
Their opposites all have static omission $c$ by
their contacts to $y$. The opposite of $p$ cannot
be ordinary, since all four contacts to $p$ would
require the same static name $b$ at $p$ as at $y$.
It too has static omission $c$: no moving error
can mark all four steps to those static vertices.
Thus there is only one position in the entire
face where both vertices are nonordinary, namely
$p$, and no proper subface containing $p$ contains
a contact. Indeed the only ordinary vertex on the
second side is $-y$.

## Choosing the two coordinates

Keep the [established two coordinates](Adjacent-Ordinary.md#assignment-through-dimension-four)
at all faces without contacts. Use the same integer
index $t$ for names as in the [no-ordinary assignment](Nearest-Ordinary.md#two-coordinates-where-ordinary-readings-are-absent).
At a face with contact targets $y,-x$ having errors
$b,c$ respectively, let $d$ be the sign of $t(b)-t(c)$.

* For a moving contact use $(0,d)$.
* For a static contact use $(d,0)$ except when there
  is a different static center on one side as just
  described. In this exceptional case use $(d,d)$.

These choices are odd and the names underlying $d$ are
fixed throughout any chain of contact faces, by the
one-reading result and the fixed-name assertion.
Suppose a positive combination on a nested chain
vanishes. By the preceding proof without contacts
there must be a contact face. Take the largest face
$F$ in the chain, which then contains a contact.
All faces below the first contact in the chain will
be called lower faces.

### Moving contacts with an outside reading

If $F$ has an outside reading, use its two layers.
A lower face cannot itself have an outside reading.
Indeed any such ordinary reading appears on both
sides, necessarily in the two layers $N$, so opposite
it on both sides are marks in the respective layers
$M$. Those marks both have the same path. This
contradicts [the constant orientation](Adjacent-Ordinary.md#an-ordinary-reading-outside-the-paths)
on the lower face.

In each position of $F$ where both vertices are
nonordinary they are marked on different paths,
with a single orientation for all these positions.
This follows since one $N$ layer is entirely ordinary.
Thus a lower face without ordinary readings has its
first coordinate of that fixed strict sign. The only
other kind of lower face possible has a single ordinary
reading on the paths and dimension three. Its
[middle square](Adjacent-Ordinary.md#the-middle-square-on-four-free-points)
has the same uniform orientation and the same sign.
So cancellation of the first coordinate excludes
all lower faces and the second cannot cancel.

### One ordinary reading with a moving contact

If $F$ uses just $L$ or $R$ as ordinary reading
and has a contact, every exact pair contains an
ordinary vertex. There can be no lower faces, since
on a proper subface, necessarily a clique, paired
ordinary readings would make a contact.

Now suppose $F$ uses just $PQ$ and has a moving
contact. Again all lower faces have no ordinary
readings. Every one of their exact pairs has
different paths. The [first coordinate](Nearest-Ordinary.md#two-coordinates-where-ordinary-readings-are-absent)
forces equality of the total weights of positions
on the two orientations, giving positive mass to
each if there are lower faces. On the positive
positions the path-zero mark is always $b$, on the
negative ones always $c$. Thus the lower contribution
in the second coordinate has strict sign $d$:
the coefficient $2T+2$ of the path-zero index
exceeds the whole range $2T+1$ of the remaining
terms, where $T$ is the largest index. This is also
the sign of the contact vectors.

### Static contacts

Only $PQ$ is ordinary in $F$, so every lower face
again has no ordinary readings. In the exceptional
case of a different static center the only possible
lower face is the single pair there, with zero
second coordinate by the [same-pair rule](Three-Step-Faces.md#two-face-coordinates).
It cannot cancel the exceptional vector.
Otherwise all contact vectors are $(d,0)$. On lower
faces every exact pair uses path one only. If the
largest lower face has no surplus center, every
center on it is static and has index $t(b)$ or
$t(c)$ according to its side. Thus every lower
first coordinate has sign $d$ or is zero.

If there is a surplus center on the largest lower
face, the side containing it has no leaves, and
that center faces a leaf. So the lower second
coordinates, which compare center masses, have
a common weak sign and at least one with strict
sign. This completes the proof.
