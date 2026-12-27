# Polygons on the spheres of short visits

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The relative count](Tree-Opening-Spheres.md#the-relative-count) ·
[One omitted point](Tree-Polygons.md#the-boundary-identity) ·
[The two rows](Tree-Critical-Pair.md#the-collapsed-solution)

## A cycle of windows

Retain one fewer complex equation in the calibration of
[the spheres of short visits](Tree-Opening-Spheres.md#the-relative-count).
We give an explicit two-dimensional filling of the resulting
polygons, using only a small part of the equal faces. The
same construction works for every number $r$ of points omitted
between successive disjoint sets.

Fix an odd $b\ge 3$ and an integer $r\ge1$. Write
$$
           N=rb+2,\qquad d=\frac{N-r}{2},\qquad e=N-d .
$$
For each directed cyclic order $W$ of $N$ points let $R_i$
be the consecutive window of length $d$ starting at $i$,
using indices modulo $N$. Use lists of $b$ slots up to cyclic
rotation. An arc changes one distinguished slot to a Johnson
neighbor, leaving the others fixed. Reversal of an arc
negates it.

Starting at the list
$$
           R_{i+1},R_{i+1+e},\ldots,R_{i+1+(b-1)e},
$$
change the first slot from $R_{i+1}$ to $R_i$ and rotate to
put the next slot first. This is the start of the next arc
with $i$ replaced by $i+e$, since $be\equiv-1\pmod N$.
In particular each $i$ occurs once. Call this $N$-gon $C_W$.
Its arcs use two consecutive windows at the changing slot.
In chronological order within that slot take $R_i$ first and
$R_{i+1}$ second. Thus the arc slides the change forward
from the beginning of the slot to the end. Across all $b$
boundaries between slots the neighboring windows are disjoint,
since the increment there is $e=-d\pmod N$.

Write $Z=\sum_W C_W$ with one term per directed cyclic
order up to rotation. There is an integral sum $B$ of squares
and triangles, specified below, with
$$
                (r!)^b\partial B=-rb\,Z.                        \tag{1}
$$
For $r=1$ this gives the
[shortest odd cycle filling](Tree-Polygons.md#the-boundary-identity).
For $r=2$ every cell is realized on the calibrated equal
faces of actual spanning tree paths. A refinement holds
even after fixing $r-1$ omitted points at each boundary.

## Omitted points and direct steps

A separator joins disjoint $d$-sets. The $r$ points outside
their union are omitted, and all other points change
membership. A direct step exchanges two points within one
slot. Use cyclic histories with $b$ separators and one
direct step, with all omissions and the two direct endpoints
distinct. Call the sum of their forward slides $H$.

Each ordered choice of the direct exchange $x\to y$ and
the $b$ successive unordered groups of omissions gives
exactly one history. Indeed a point omitted once has two
absences at that separator and otherwise alternates at
separators. Each direct endpoint alternates at every
separator and toggles at the direct step. This is consistent
because $b$ is odd. The cardinalities are constant within
slots, and those of consecutive slots sum to $2d$, so they
are all $d$.

Every polygon arc gives such a history. In a cyclic sequence
the number of toggles of each point is even. Hence its number
of omissions plus direct incidences is odd. Their total
over all points is $rb+2=N$, so each occurs once.
Conversely, relabeling acts transitively on the histories.
There are $N!/(r!)^b$ of them and $N!$ polygon arcs with
multiplicity. Thus
$$
                         Z=(r!)^b H.                             \tag{2}
$$

## A filling by two moving steps

For $B$ take all cyclic histories with $b$ separators whose
omitted groups partition all but two points $u,v$. Use
two direct steps $qu,qv$ for one of the omitted points $q$.
Include all consistent labelings by the $d$-sets, once each.
Cut at the separator omitting $q$ and name the direct steps
in the resulting order. Give their positions $x,y$ within
their respective slots the orientation $dx\wedge dy$.
This gives a square if they are in different slots and a
triangle $0\le x\le y\le1$ otherwise. On the diagonal
the two steps compose to a direct exchange on $u,v$.

A step meeting a separator at which neither endpoint is
omitted can be commuted through it. The membership of
each endpoint toggles at that separator, so the reversed
exchange on the same two points is legal on the other
side. The labels outside the collision are unchanged.
These sides cancel in pairs. Indeed the cut omitting $q$
is unchanged and a coordinate at zero becomes one, or
conversely, with the other step retaining its orientation.

In the remaining collisions $q$ is omitted at the separator.
The direct step and separator compose to a separator with
$q$ replaced in its omitted group by the other endpoint
of this step. The possibilities $x=0$ and $y=1$ both carry
the negative of the forward slide of the remaining step.
A triangle diagonal carries the positive forward slide.

For a fixed history of $H$, each of the $rb$ omitted points
can expand its direct step to two steps through that point.
The memberships determine the order uniquely. This gives
$rb$ diagonals. Conversely, to expand a separator choose
one of the $rb$ omissions and either endpoint of the direct
exchange. Replace that omission by the chosen endpoint
and exchange the two adjacent to this separator. Of the
two orders, exactly one works, according as the chosen
endpoint is present before or after the original separator.
Thus there are $2rb$ incident sides. Both constructions are
reversed by composition. It follows that $\partial B=-rbH$,
giving (1).

This proof also works with a cyclically indexed family of
fixed, disjoint $(r-1)$-sets $F_j$ required among the
omissions at the respective separators. Keep the indexing,
and allow $q$ only among the remaining $b+2$ points.
Commutations preserve the fixed omissions. Each history
now has $b$ diagonals and $2b$ incident sides. Writing
$H_F,B_F$ for the restricted indexed sums gives
$$
                         \partial B_F=-bH_F.                     \tag{3}
$$
The change of a slot may therefore be tested with the
identities and positions of these fixed points still visible.

## The equal-face interpretation when two points are omitted

Put $r=2$, $a=b+1=2s$, $m=a+1$. Then $d=b$, $N=2a$,
$e=a+1$. Add centers $p,q$ to these $N$ points. At an equal
visit represent the complementary pair by its member
containing both centers and delete them. The label is a
$b$-set. Use the first $s-1$ odd Fourier integrals of the
membership sign of $p$ on the equal faces.

At a common zero the number of alternating runs, including
the complementary continuation, is at least $b$ by the
[sine-product argument](Tree-Frequencies.md#a-class-with-many-alternating-visits).
It is odd and each change of centers costs at least two
exchanges. Only $2b+3$ exchanges are available. Thus the
number is exactly $b$, with runs regularly spaced by the
[Blaschke lift](Tree-Blaschke.md#odd-blaschke-products-for-step-signs).
Use them as the slots of length $1/b$, modulo translation.

On the sphere for $U$ in the
[relative count](Tree-Opening-Spheres.md#the-relative-count)
use $W=(x_1,\ldots,x_a,y_1,\ldots,y_a)$, indexed from one.
The visits $A_j$ and $B_j$ in that description have labels
$R_{j+1}$ and $R_{j+1+a}$, respectively. Indeed deleting
both centers from $A_j$ leaves
$x_{j+1},\ldots,x_a,y_1,\ldots,y_{j-1}$. For $B_j$ first
take its complement.

The common zero locus there is precisely the polygon $C_W$.
With $a=b+1$ available entries, either one is omitted or
one run contains two consecutive entries, including a
possible pair across the complementary cut. In the latter
case the labels within the double slot advance by one,
while across runs they advance by $a+1$. These increments
hold also at the cut since the continuation complements
the signs. All single slots have duration $1/b$ and the
two entries share the remaining $1/b$. Moving the change
from beginning to end gives the arc above. Every one of
the $a$ double positions and two choices of its sign occurs,
giving the $2a$ arcs. At their ends one entry disappears
and the next position can split. Varying $U$ gives all
directed cyclic orders of $W$ with the same multiplicity.

Every cell of $B$ lifts to this common zero locus on the
equal faces, without requiring it to stay on one sphere.
To see this, alternate the center states across the
separators, taking complements of representatives in the
empty slots. Each separator now changes both centers and
its two omitted points, by two exchanges pairing one
omission to each center. Give the intermediate mixed visit
time zero. Direct steps are single exchanges. The edges
so far form a forest of two stars with two additional
leaves attached to one of their ordinary vertices, namely
the repeated point of the direct steps. The two components
have all degrees odd. There are $2b+2$ edges.

Expand either direct step through the center of the other
component. The starting membership at that center determines
the order uniquely. This connects the forest to a tree,
increasing that center's degree by two and retaining the
same equal visits when the intermediate time is zero.
There are now $2b+3$ exchanges as required. Every split of
the two direct times in its square or triangle is valid,
including the boundary by deletion of zero intervals.

## A consequence for tests on colors

A real antisymmetric score on the arcs that sums to zero on
each indicated square and triangle has total circulation
zero over the polygons. It also has sum zero on the
restricted slides in (3) when used on the corresponding
indexed lists.

For $r=2$, a run of $a$ consecutive windows of one color
in $W$ gives a monochromatic row of the
[critical pair](Tree-Critical-Pair.md#the-collapsed-solution)
after rotation. Thus the one-change question would follow
from such a score with strictly positive circulation on
every polygon lacking such a run. However, [the individual
contractions](Tree-Polygon-Contractions.md#the-individual-obstruction)
now force circulation zero on every polygon, even before
averaging the orders. The local constraints alone rule out
this construction whenever even one polygon lacks the run.
