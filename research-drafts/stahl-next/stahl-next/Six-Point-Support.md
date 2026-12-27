# A negative excess at or beyond the first three-unit distance

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[One-step bound](One-Step-Faces.md) ·
[Lower coordinates with contacts](Contact-Layers.md) ·
[Finite calculation](support_grids.cpp)

## Result

Suppose a saving on $KG(2n,n-1)$ at demand $1+e(C)$
uses $W+3$ names, with nonnegative integral point weights
of sum $W$. For **every** [complementary monotone extension](Opposite-Slices.md#two-distances)
after equalization, the first distances $r,q$ of excess
at least three and four satisfy
$$
                                  r+q\le n .
$$
Equivalently there is a pair of **negative excess at
distance at least $r$**, since $E(X,Y^c)=3-E(X,Y)$.

By the [one-step bound](One-Step-Faces.md#result) suppose
for contradiction $q+r=n+1$. Write $m=n-q=r-1\ge2$.
Then $q\ge2m+1$ by [opposite slices](Opposite-Slices.md#two-distances)
and $n\ge13$ by the [prices through twelve](Three-Residual-Colors.md#result).
In particular $q-3>m$.

Use a shortest four-unit interval $IK,JK$ with both
offsets one. Here $|I|=|J|=q$, and $K$ and the unused
exterior $V$ each have size $m$. Write $x$ for an internal
$q$-set in $I\cup J$, with $K$ understood, and $-x$
for internal complementation. Use the [central faces from scores](Four-Step-Faces.md#central-faces-from-scores)
with degrees one through seven and alternating point pools.
This gives an odd map of $S^6$ into faces of dimension at
most six, all their vertices in $|2p-q|\le4$ for
$p=|x\cap J|$. A positive-dimensional face varies on
one more point than its dimension. Each has diameter at
most three and we include all subfaces.

Recall the [four residual names and point lists](Three-Residual-Colors.md#the-lists-and-four-remaining-names).
Write $L,P,R,Q$ for $L,P_0,R,Q_0$, respectively. An
ordinary reading on a side is the singleton or pair
read at a **clean** vertex there. A face is paired if
the sets of ordinary readings agree on its two sides.
A contact is an equal ordinary reading at $x,-y$ with
$x,y$ adjacent. We allow all contacts, including contacts
with errors at their targets.

We first give local tests on six and seven free points.
They apply directly to any such face in the band. They
do not require a global theorem forcing a contact.

## States and distances

At each vertex keep a reading $H$ and at most one
error, recording the location and a sign $+$ for a
surplus, $-$ for an omission. Use the [one-error bound](Error-Selectors.md#two-errors-are-impossible),
[leaf rule](Ten-Coordinates.md#which-errors-can-occur-at-a-leaf),
[clean vertices](Three-Step-Faces.md#the-other-clean-vertices)
and [extra ranks](All-Band-Contacts.md#the-extra-ranks).
These give the following enlarged list of possibilities.

| Error | Reading |
|---|---|
| None | All singletons, $LR,PR,LQ,PQ$, or $\varnothing,LPQ,RPQ$ |
| Surplus on an absent point | $\varnothing,PQ,L,R,P,Q$ |
| Omission on a present point | $PQ,LPQ,RPQ$ |
| Static surplus | $\varnothing,PQ$ |
| Static omission | $PQ$ |

Here static means a name outside the point lists and the
four residual names. An omission at the empty reading
would have offset $-2$. On a step avoiding its mark the
departing list alone loses at least $s-1$ names, above
capacity. Such a step exists in the band by exchanging
within a pool. A surplus at $P$ or $Q$ is exceptional,
requiring an ordinary exact antipode by
[separation](All-Band-Contacts.md#separation-across-an-exceptional-vertex).

Use actual free point masks $U$ on both sides. At
opposite positions the masks are complements. A point
fixed on either side reverses across sides. All fixed
point locations share one placeholder, and all static
locations another. At a vertex the offset is
$z=|H|-1$ plus the signed error, zero if absent.

For a pair of states compute $E$ from the Hamming
distance of the readings. For each erroneous name add
one if its underlying point keeps its membership, and
subtract one if it changes, always adding one for a
static error. If the **same name** is erroneous at both
ends, add nothing for either. When the two recorded
locations coincide allow both possibilities. This can
only enlarge the set of allowed pairs.

Within a side write $d=|U\triangle W|/2$ for two masks.
Require $E\le d$ by the step bound. For a step from
offset $z$ to $z'$ also require
$$
            E+z'-z\le 2(1-z),\qquad E-z'+z\le2z
$$
by the [gain and loss capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
A clean nonordinary vertex cannot neighbor an ordinary
vertex by the clean-vertex test.

Across sides put $d=\lfloor |U\triangle W|/2\rfloor$.
With six or seven free points this means $x,-y$ at
internal distance $q-(3-d)$, where $d(x,y)=3-d$.
The comparison with $q$ and complementation therefore
give
$$
    E\ge0,\qquad E\ge1\ \text{if }d=3,\qquad
                   E\le3\ \text{if }d<3 .
$$
Here the first bound uses $q-3>m$. The upper bound
applies even at cross comparisons of distance $q-1$.

## Two steps compared at once

At $d=2$ across sides, if $E=0$ then $xK,yV$ form a
shortest three-unit interval. Every common list is full
by [the exterior formula](Signed-Intervals.md#an-additive-array-of-exterior-distances)
since $n-r=q-1$. The two starts $x,-y$ thus have the
same offset $z\in\{0,1\}$. For the steps
$$
                            x\to y,\qquad -y\to -x
$$
the targets have offset $1-z$ and each step has excess
one. At $z=0$ the losses agree on both steps and at
$z=1$ the gains agree. Test these equalities on the
four residual names. These are the conclusions of
[full lists](Signed-Intervals.md#rigidity-on-all-proper-intermediates),
using the complement at the far endpoint.

If both starts are ordinary they give a contact.
The two targets cannot have the same ordinary reading,
since the two change sets differ in their extras.
Use the [local target calculation](Paired-Contacts.md#preliminaries),
which only needs [the arrays of this one edge](Contact-Arrays.md#the-exterior-lists-of-one-edge),
with exceptional targets excluded by separation.
Explicitly a nonordinary target marks the arrival with
an omission at $z=0$, or the departure with a surplus
at $z=1$, with one further possibility of a static
omission for a contact at $PQ$. If both targets are
nonordinary they agree in reading and signed location.
Indeed the two change sets together cover the natural
changes of the step and differ only in the extras.
A missed natural change on one side is the other
side's extra, and an off-step error has to be static.
With two moving errors this leaves the same two
reading changes on both sides. A moving and a static
error cannot coexist since the static one uses just
the natural changes and one further name.

When the two starting errors have the same recorded
location, we omit these two-step tests, keeping just
the pairwise tests including the offset restriction
for a zero-excess comparison.

## Testing support

The [checker](support_grids.cpp) represents $L,P,R,Q$
by masks $1,2,4,8$ and the fixed and static locations
by $128,256$. At each position on each side start
with a domain of possible states, allowing any of the
ordinary readings under consideration. Place specified
witness states, intersecting every domain with the
pairwise conditions against each such state.

For a position $x$, try each pair of remaining states
at $x,-x$ passing their pairwise test. For **each**
other position $y$ on the first side, require some pair
at $y,-y$ satisfying all six pairwise tests on the four
states. When $x,y$ are adjacent, also require the
two-step tests above in both directions. Project the
surviving pairs at $x,-x$ onto the two domains there,
and repeat over all positions until a domain empties
or nothing changes. An actual assignment survives
every update, since its own states at $y,-y$ always
supply the required support.

Replay both calculations below with

~~~sh
g++ -std=c++17 -O3 support_grids.cpp -o /tmp/support-grids
/tmp/support-grids
~~~

## Three incident readings on six points

Suppose a paired five-dimensional face has three
ordinary readings of Hamming diameter at most two.
**On at least one side no proper subface contains
all three.**

For three singletons the claim holds on both sides.
Indeed in a proper subface any two occurrences of
different singletons must be at distance two. With
at most five free points one can index by pairs or
missing pairs in diameter two, and three disjoint
pairs do not fit.

Otherwise let $A,B$ be the two singletons of a pair
$C$, or two pairs incident at the singleton $C$.
Proper subfaces containing all three on both sides
would force $A,B$ at distance two on each side.
Take the side with the smaller free rank first.
Rank one is impossible. In rank two put the positions
of $A,B$ at masks $3,12$, and in rank three at
$7,25$, by permutation. Try all ordered positions at
distance two on the other side, including free rank
four when the first rank is two. Interchanging $A,B$
and interchanging $L,R$ and $P,Q$ simultaneously
leave just the following triples $(A,B,C)$ to test.
$$
                 (1,4,5),\ (2,8,10),\ (2,4,6),\
                 (5,9,1),\ (6,10,2).
$$
With only these three readings allowed as ordinary,
the counts for **each** triple are as follows.

| Free ranks | Ordered choices | After placement | With support |
|---|---:|---:|---:|
| 2 and 4 | 90 | 79 | 0 |
| 3 and 3 | 180 | 163 | 0 |

This proves the claim, including the case $r=3$ when
the diameter hypothesis holds for the ordinary readings.

## Nonincident readings when $r=3$

On a side of a face the ordinary readings have Hamming
diameter at most two when $r\ge4$, since the face has
diameter at most three. For $r=3$ disjoint pairs are
still impossible, but one can have a singleton $a$
and a nonincident pair $bc$. They must be at distance
three. We prove two statements.

1. On a paired face there is no such nonincidence.
2. On unpaired faces choose a reading present only on
   one side, with singleton priority. In a nested chain
   one cannot choose $a,bc$ on the left and $c,ab$ on
   the right for consecutive names $a,b,c$ in the
   four-cycle of allowed pairs.

The free ranks are three and three or three and four.
Take free rank three on the left, exchanging $a,c$ in
the second assertion if necessary. Use the [complete grid](Adjacent-Three.md#a-complete-grid)
between the actual witnesses, on each side. This local
calculation uses only the shortest three-unit interval
between the nonincident readings. It does not exclude
contacts elsewhere. In particular $a,b,c$ must be
consecutive in that order, so $b$ is determined by
$a,bc$. For the first assertion the opposite grid
therefore has the same path. For the second it has
the reversed path, using the chosen witnesses.

In the reversed case there is no ordinary $a$ on the
right or at the position on the left opposite the
chosen $ab$, by [singleton priority](Impure-Contact.md#singleton-priority-at-three-exchanges).
Indeed on the right there is a column of three clean
$bc$ neighbors of $c$ in the grid. An ordinary $a$
would have to be at distance three from all three.
On six points this is impossible. On seven, taking
missing triples on the right, those three triples
use five points together. No triple avoids them all.
An ordinary $a$ opposite the chosen $ab$ would thus be
an unmatched singleton on its subface.

For the check place the left witnesses at masks $7,56$,
with point $8$ the special arrival if any. On the
right take ordered disjoint triples $x,y$ and add
all remaining free points to both. Use all three
modes on each side and all choices of the special
arrival in $y$ on the right. To specify the placements,
for each departure $i$ and arrival $j$ take the two
neighbors exchanging $i,j$ from the two respective
ends of a grid with path $a,b,c$. Ordinarily place
$ab,b$ there. In mode one with special arrival $e$,
replace the first by $a$ with surplus on $e$ when
$j\ne e$, and the second by $\varnothing$ with surplus
on $e$ when $j=e$. In mode two replace the second by
$bc$ with omission on $e$ when $j\ne e$, and the first
by $abc$ with omission on $e$ when $j=e$. Mode zero
has no replacements.

Allow all ordinary readings except for the singleton
priority restrictions in the reversed case. The paths
up to simultaneous interchange of $L,R$ and $P,Q$ are
$$
                     (1,4,2),\ (1,8,2),\ (2,8,1),\ (2,4,1).
$$
The counts below are per path. The special path is
$(1,8,2)$.

| Free points | Right path | Left path | Initial | After placement | With support |
|---:|---|---|---:|---:|---:|
| 6 | Same | Other | 420 | 6 | 0 |
| 6 | Same | Special | 420 | 13 | 0 |
| 6 | Reversed | Any | 420 | 0 | 0 |
| 7 | Same | Other | 2940 | 37 | 0 |
| 7 | Same | Special | 2940 | 88 | 3 |
| 7 | Reversed | Any | 2940 | 0 | 0 |

All three surviving cases have $x=112$,
$y\in\{11,13,14\}$, mode one on the left and mode
two on the right with the same special arrival $8$.
These are impossible. By the [point orientation](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
an erroneous leaf containing $L$ requires the erroneous
point unselected, hence in $J$ for a surplus and in $I$
for an omission. Here the left grid has $L$ with a
surplus and the right grid has $LPQ$ with an omission
on that very point. This proves both assertions.

## Finishing with six coordinates

Thus on either side of a paired face the ordinary
readings have Hamming diameter at most two. There
are at most three and their [ordinary vectors](Three-Step-Faces.md#four-ordinary-coordinates)
are linearly independent by the [three-reading argument](One-Step-Faces.md#at-most-three-ordinary-readings-when-the-diameter-bound-holds).
For the two narrow bands use [the same shortest-path argument](All-Band-Contacts.md#lower-faces-and-ordinary-diameter)
there. It uses no assumption on contacts.

Use the [six-coordinate assignment](Adjacent-Ordinary.md#the-six-coordinates)
with the new lower coordinates of [contact layers](Contact-Layers.md#result).
Explicitly, on paired faces of dimension at most four
use just those last two coordinates, except in dimension
four with one ordinary reading in $\{L,R,PQ\}$. On
the remaining faces use just the first four coordinates.

* On an unpaired face take the vector of an ordinary
  reading present on only one side, with singleton
  priority. Use it positively on that side and negatively
  on the other.
* Choose $u$ outside the span of every three or fewer
  ordinary vectors, with sufficiently small positive
  norm. Use $\pm u$ in paired dimension six.
* In paired dimension five with at most two readings
  use $\pm w$, with $w$ outside every span of three or
  fewer ordinary vectors and every span of $u$ with two
  or fewer ordinary vectors.
* In paired dimension five with three readings in $A$
  use $u+\sum_{H\in A} v_H$ on the side whose **opposite**
  has no proper subface containing all three, by the
  six-point claim. Use the negative on that opposite side.
* On the exceptional paired faces of dimension four use
  a generic vector with opposite signs, chosen outside
  every span of at most three other possible vectors
  in these coordinates.

All generic choices avoid finitely many proper subspaces.
Keep the assignment odd, breaking ties arbitrarily. Extend
linearly on the barycentric subdivision. By Borsuk–Ulam
some positive sum along a chain of faces vanishes.

An exceptional four-dimensional face cannot occur since
at most one ordinary vector up to sign occurs below it,
and there are at most two faces above it. A face using
$w$ cannot occur since its lower choices use at most
two ordinary vectors, with at most one further vector
or $u$ above.

In the three-reading case of dimension five, normalize
its coefficient to one. All lower first-coordinate-group
choices are signed vectors from $A$. To cancel the
component transverse to their span requires a top face.
If paired this removes the $u$ term exactly. If unpaired
its contribution is $O(\|u\|)$ by projection onto the
orthogonal line, with a uniform constant by finiteness
of the possible readings and vectors. Thus for $u$ small
enough, independence forces all three lower choices with
the same prescribed sign, as in [the boundary argument](One-Step-Faces.md#the-unpaired-vectors-at-the-boundary).
These choices then occur on a proper subface on the
side excluded by construction.

A paired top face alone among the higher paired cases
cannot occur either, since its at most three ordinary
readings cover all the lower choices and cannot span $u$.
For the remaining unpaired choices [the ordinary vector argument](Two-Step-Faces.md#choosing-unpaired-readings)
excludes cancellation when $r\ge4$. At $r=3$ the
[signed boundary calculation](One-Step-Faces.md#the-unpaired-vectors-at-the-boundary)
would require exactly the reversed nonincidences ruled
out above. Indeed different nonincidences on one side
form a matching since all positions at distance three
from a fixed one form a clique. The same reading cannot
be chosen on opposite sides along a chain by nesting.
This leaves only the lower paired faces, where the last
two coordinates cannot cancel by contact layers. The
contradiction proves the result.
