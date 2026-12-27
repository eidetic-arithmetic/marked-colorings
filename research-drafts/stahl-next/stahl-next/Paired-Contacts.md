# Opposite ordinary vertices cannot coexist on a small paired face

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Successive contacts](Contact-Squares.md) · [Lower paired faces](Adjacent-Ordinary.md#paired-faces-of-diameter-two)

## Result

Suppose $q+r=n+1$ and take a face in the
[central band](All-Band-Contacts.md#result) of dimension at
most four, for a shortest four-unit interval as before.
Suppose it is paired, so the sets of ordinary readings on
the two sides coincide. Then **no exact pair consists
of two ordinary vertices**.

In particular a contact on such a face has errors at
both targets. At a singleton contact both errors are
omissions of distinct names on the same arrival. At a
pair contact both are surpluses of distinct names on the
same departure, or both are static omissions of distinct
names at $PQ$. In the two moving cases the point is the
same for every contact of the given reading on the face.

## Preliminaries

Recall that ordinary means clean with a singleton or pair
reading, and write $-x$ for the internal antipode. By the
[two-reading bound](Nearest-Ordinary.md#a-smaller-restriction-on-the-two-sides)
there are at most two ordinary readings on the face,
incident if two. The [exceptional cases](All-Band-Contacts.md#separation-across-an-exceptional-vertex)
do not occur by pairing and diameter at most two.
There is no directed walk of two contacts in the face
or its opposite. Such a walk would give a
[pure singleton contact](Contact-Squares.md#result)
and thus at least three ordinary readings in the paired
set.

For a contact $x\to y=x-i+j$ at reading $A$, the two
steps from $x,-y$ make the same changes except for one
different extra on each side. Their union covers all
[natural changes](Contact-Arrays.md#the-exterior-lists-of-one-edge).
The possibilities for a nonordinary target are therefore

* a triple containing $A$, with an omission on $j$,
  if $A$ is a singleton,
* the empty reading with a surplus on $i$, or a static
  omission with unchanged reading $PQ$, if $A$ is a pair.

Indeed a natural change missed on just one step is an
extra of the other, hence on the arriving list for gains
or the departing list for losses. Fullness then requires
two changes of reading, both gains or both losses. An
error off the moving lists would have to be the sole
change beyond the natural changes. Such an error can
only be static since the two step arrays are confined
to names distinguishing $xK,yV$, and a static error
cannot be at a singleton.

If both targets are nonordinary, they have the same
type in this list, with distinct erroneous names. A
moving error requires two changes of reading, so its
change set could not differ from that for a static
error in just the one extra. In the moving case the
reading changes on the two steps coincide. In particular
the erroneous name at $y$ is the natural extra at $-y$,
and conversely for $-x$.

## Two ordinary readings at one position

Suppose $x$ reads ordinary $A$ on the first side and
$-x$ ordinary $B$ on the second. They are distinct by
positive excess. Take $-y$ reading $A$ and $z$ reading
$B$. Both $y,z$ differ from $x$. If both are neighbors
of $x$, we have the forbidden walk $z\to x\to y$.

We repeatedly use the following observation. At a common
neighbor of two vertices at distance two with ordinary
readings $A,B$, a nonordinary vertex must have one of
these readings with a point-list error. Indeed a clean
empty or triple cannot neighbor an ordinary vertex by
[the offset test](Three-Step-Faces.md#the-other-clean-vertices).
A list error not moving on a step to an ordinary vertex
requires an unchanged reading, as does a static error.
The two steps use disjoint points. This also shows that
the mark must move on the step to the other reading.

First suppose $y,z$ are both at distance two from $x$.
Index the free choices by pairs on four or five points,
complementing if necessary. The pairs $y,z$ avoid $x$,
so they share a point. Take $w$ consisting of that point
and one point of $x$. It is a neighbor of all three.
On both sides the preceding observation applies at
$w,-w$. If either has an error the exact pair is
impossible. Indeed a single error cancels a change,
and both readings differ by at most one bit. With two
errors the only possible erroneous reading among $A,B$
is the same on both sides, since $L,R$ are outside
$PQ$. Equal readings with list errors cannot be opposite.

Thus both are ordinary. Their order cannot reverse the
order at $x$ by the [exchange test](Nearest-Ordinary.md#the-exchange-test-at-the-last-gap).
But the same order gives $z\to w\to y$, also impossible.

## One neighbor and one distance-two witness

By exchanging sides if necessary we now have $x\to y$
with $d(x,z)=2$. The target $y$ must have an error, since
a pure contact gives three readings. Its mark, if any,
is the arrival $j$ for singleton $A$ and the departure
$i$ for pair $A$.

In fact $d(y,z)=2$. If adjacent, the step from $x$ to
$y$ is the first step towards $z$, and neither moving
point is used on $y\to z$. But the reading at $y$
differs from $B$ and its error is off that last step,
impossible.

The geometry is now confined to five free points.
Use actual free choices on the first side, writing
$ik$ for $\{i,k\}$ and so on. The only possibilities
up to permutation are below. The last column specifies
a common neighbor $w$ of the three choices.

| Rank | $x$ | $y$ | $z$ | $w$ |
|---:|---|---|---|---|
| 2 | $ik$ | $jk$ | $lh$ | $kl$ |
| 3 | $ikl$ | $jkl$ | $ijh$ | $ijl$ |

The vertex $w$ cannot be ordinary $B$ because of
$w\to x\to y$. If ordinary $A$, it gives $w\to y$.
Then $-w$ cannot read ordinary $B$ because of
$z\to w\to y$. So $-w$ has the same error type as
$y$. If static, the error and the reading change
already violate the step bound against $-x$ at $B$.
If moving, its mark is the same point as the mark at
$y$ since the erroneous name at $y$ belongs to the
moving list. This point has the same membership at
$x,w$ as both contacts make the indicated arrival
or departure. Again $-w$ cannot neighbor $-x$ at $B$.

Thus $w$ has an error. By the observation above, if
it reads $A$ its mark moves on $w\to z$. That step
uses neither point of $y\to w$, as seen in the table.
When $y$ has a moving error its reading differs from
$A$ in two bits, and the fixed mark at $w$ offsets
any saving at $y$. When $y$ has a static error both
errors are unchanged in point membership and distinct.
Neither is possible on $y\to w$.

Consequently $w$ has reading $B$ with a mark on
$x\to w$. Its antipode $-w$ cannot be ordinary since
one list error cancels a change at exact antipodes.
It is erroneous as well, by adjacency to ordinary
vertices $-x,-y$. The possible erroneous readings $B$
are $PQ,L,R$.

### The pair $B=PQ$

Here $w$ has an omission on the arrival from $x$.
Indeed the step from $w$ to the clean $B$ at $z$
keeps the mark fixed. A surplus at $w$ would give
offset two, incompatible with gaining a full arriving
list on that step.

At $-w$ a reading on the same path as $PQ$ is
impossible by the [exact-pair test](Three-Step-Faces.md#antipodal-pairs-on-the-same-path)
for a center with a list omission. A leaf $L$ or $R$
differs in three bits from $B$ at the neighbor $-x$,
also impossible. Thus $-w$ has the empty reading and
a surplus of the very name omitted at $w$, since
distinct errors would cancel both reading changes.

In rank three the mark is $j$, which is fixed between
$-w,-y$. An empty reading with this surplus cannot
neighbor the clean singleton $A$ there. In rank two
the mark is $l$. Compare $y,-w$. The first has a
triple with an omission on $j$, the second the empty
reading with a surplus on $l$. Both points have equal
memberships across this comparison, so the excess is
five at distance $q-1$, impossible.

### The singleton $B=L$ or $R$

Now $w$ has a surplus on the departure from $x$.
At $-w$ an error on the same path is impossible by
the same exact-pair test. Reading $PQ$ would differ
in three bits from $B$ at $-x$. Thus $-w$ has a
triple containing $B$ with an omission. Its mark must
move on both steps to $-x,-y$, since their ordinary
readings are different from a triple. The mark must
therefore be a common arrival on the two steps to
$-w$. In rank two these arrivals differ. In rank
three the common arrival is $k$, the very point of
the surplus at $w$. But reversed membership with
errors at this point forces [opposite leaf names](Ten-Coordinates.md#which-errors-can-occur-at-a-leaf)
on the two paths, contrary to the triple containing $B$.

This proves the assertion about exact pairs.

## The erroneous names agree across contacts

A stronger conclusion holds. For a given reading $A$,
over all contacts $x\to y$ in the face at $A$, the
erroneous name at $-x$ is fixed, and so is the one
at $y$. The two names differ. Consequently the choice
of moving or static is fixed, and in the moving case
so is the point.

By the exact-pair assertion both targets are nonordinary,
so the preliminary classification applies. Suppose first
that the free choices have diameter two, and two contacts
are $x\to y$ and $z\to w$. We show agreement at $-x,-z$.
If $x,z$ are adjacent, the two errors cannot have different
names unless a mark moves on this step.

In fact every moving contact of the given reading uses
the same mark. For a singleton use the side of free rank
two, passing to the opposite face and the reversed
antipodal contacts if necessary. For a pair use the side
with two free absences and take these absences as the
indexing pairs. Either way the distinguished point is
the arrival in pair notation. A mixed comparison of
moving and static contacts is needed only for reading
$PQ$, so the same conventions apply.

Suppose $z\to w$ is moving, and $x\to y$ static or
moving with a different mark. If $x,w$ are adjacent
then $x\to w$ is also a contact, with the prescribed
errors at $-x,w$, incompatible with the classification.
Equality is excluded by positive excess. Likewise $z,y$
are at distance two. Write the pairs $x=ai$, $y=aj$,
where the letters here denote points. Thus $z$ is
disjoint from $aj$, and $w$ disjoint from $ai$.
If $w$ contains $j$ then its arrival is $j$, the
one from $x\to y$. This only leaves the case of
static errors at $y,-x$. But $y,w$ then intersect
at $j$, and distinct errors with neither point moving
are impossible at equal or neighboring positions.
If $w$ omits $j$ it uses both remaining points $l,h$
of the five-point set. By adjacency $z=il$, $w=lh$
up to exchange of $l,h$. Now $x,z$ are adjacent with
both $j,h$ unmoved, again impossible. For a clique
face all cross positions of contacts are already
adjacent or equal, so the same conclusion is immediate.

Thus any two positions $x,z$ of this kind have identical
error at $-x,-z$ if adjacent, since a common mark
would have the same membership there. Suppose they
are at distance two. Take any intermediate $b$. If
$-b$ is ordinary at $A$, then $x\to b$ and $z\to b$
are contacts. In the moving case this is impossible
since the common mark does not move from $x$ to $z$.
In the static case the fixed extra at $-b$ determined
by its [exterior steps](Contact-Arrays.md#the-exterior-lists-of-one-edge)
is the static omission at both $-x,-z$.

No other clean reading is possible at $-b$. It would
have to be the reading of $-x$ since its error is fixed
on the step. This leaves only a clean empty or triple
in the moving case, impossible since all their neighbors
require a mark on the moving point. Finally if $-b$ has
an error, it agrees with the error at $-x$ or at $-z$
because its mark cannot move on both steps. Then this
mark too is fixed throughout, proving agreement at
both ends. This establishes the assertion for $-x,-z$,
and the opposite face gives it for $y,w$.
