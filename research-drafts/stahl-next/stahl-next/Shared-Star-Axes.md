# Projecting an edge between full stars

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A four-unit saving on the axis

Use the [six-dimensional matching cube](Matching-Squares.md#an-exact-projection)
with $m$ marks, and write $s_i,t_i,u_i=s_i-2t_i$ for
marks, flags and marks outside flags on axis $i$.
Suppose the endpoints of an edge in direction $v$ are
both full stars, with all their incident edges marked
and none of them flagged. Use an
[aligned orientation minimizing boundary charges](Flag-Price.md#orienting-the-flags)
on axis $v$, with at most four flags on that axis, and
suppose the two resulting slabs have at most six flags
per direction. Then
$$
                            u_v\le m-28.
$$
Thus in the [weighted star problem](Separated-Stars.md#sufficient-cube-tests),
each axis supporting an edge of $A$ can save four units
over the ordinary price bound $u_v\le m-24$.

### A witness at price thirteen

Keep every original horizontal mark and add just the
repairs for projected flags. A slab containing a full
star $x$ pays at least [thirteen](Full-Star-Slabs.md#result).
If it pays thirteen, some projected flag incident to
$x$ has its opposite edge **originally marked**.

Indeed if no such flag exists, switch the bit on every
flagged edge at $x$. This removes precisely the flags
meeting $x$. Every changed square has original marks in
both directions at $x$. Delete the opposite repairs of
the removed flags. These were unnecessary for the support
of any unchanged square, since the projection keeps the
original horizontal square sums. No square at $x$
contains one of the deleted edges. The changes preserve
the star and the price, as exactly one mark disappears
per removed flag. But price thirteen is impossible at
a star untouched by flags by the full-star slab theorem.

### The two slabs

The two stars reduce to the same vertex $x$ in opposite
slabs. If either slab pays thirteen, take a witnessing
flag there. In its [group of four lifts](Curl-Projection.md#the-repair-table-in-every-dimension)
both original flags vanish, since the two original edges
at $x$ are unflagged. By the group parity identity the
projected flag occurs in both slabs. This group has
combined price two. It has two original marks at $x$,
plus at least one more original mark per slab using
this group as its witness. Thus every price-thirteen
slab contributes one unit of loss in the combined price
relative to the original horizontal mark count, even
when both witnesses belong to one group.

If $h$ of the slabs pay thirteen, they therefore have
combined price at least $28-h$ and at most
$m-s_v+2t_v-h$, since the positive group increases cost
at most $2t_v$. This proves the claim.

## A single odd direction serves all stars in a slab

There is a simultaneous form of the witness observation.
Suppose a projected five-dimensional slab has price thirteen,
at most six flags in every direction and a nonempty set $X$
of full stars using original horizontal marks. Then **one
direction $j$ has an odd number of flags and at every
$x\in X$ its incident $j$-edge is flagged and the opposite
edge is originally marked**.

There is at least one odd flag count by the
[full-star slab theorem](Full-Star-Slabs.md#result).
In any odd direction the count is at most five. If some
$x\in X$ has an unflagged edge in this direction and its
opposite is originally marked, switching this edge bit
would create a flag without adding a mark. The count
would stay at most six, and price twelve at a full star
is impossible.

Now suppose each odd direction has at least one star where
the opposite edge is absent from the original marks. In
each such direction choose one such star and switch the
incident edge bit. Mark the opposite edge exactly when the
resulting pair is flagged. Thus for every toggle the number
of marks and the number of flags change by the same amount,
preserving price. Every affected square is supported on two
original marks at a star, and no deleted repair is needed
for the original horizontal square sums. All flag counts
are now even and at most six, again impossible. This proves
the assertion.

### Consequence at combined price twenty-five

Suppose a six-cube has stars $A$ of diameter at most four,
with all incident marks unflagged. Project along $v$ with
$t_v\le4$, using the aligned minimum-charge orientation
and obtaining two light slabs as before. If $u_v=m-25$,
then all stars lie in one slab $Q$. This slab pays thirteen
and the opposite slab $P$ pays twelve. These are forced by
the two lower bounds and the combined upper bound 25.

Take $j$ from the simultaneous witness on $Q$. Write $b$ for
the number of distinct folded $j$-edge positions at the stars
in this slab. Then $t_j$ is odd and, for an odd integer
$N\ge b$,
$$
    t_j+N\le6,\qquad s_v\ge t_j+2N,\qquad u_j\ge b+N.       \tag{1}
$$
If $t_v=0$ we even have $u_j\ge2N$.

Indeed the [group parity identity](Flag-Equality.md#transferring-parity-back-to-six-dimensions)
gives odd $t_j$ since $P$ has even counts. The combined
price is tight so no group can lose a unit from its original
mark count. In each of the $b$ witness groups $Q$ has two
original marks paying just one. To avoid a loss the same
group in $P$ must be flagged with both marks repaired.
Thus these groups are new in both slabs.

Because $P$ has flags in direction $j$, it can have no
unflagged extra marks there. Doubled original flags would
either lose price if retained or leave extras if removed.
Each original flag therefore groups singly and projects to
$P$, since otherwise it would leave an extra mark in $P$.
Let $N$ count the new groups flagged on both sides.
The projected flag counts on $j$ are $t_j+N$ in $P$
and $N$ in $Q$, so $N$ is odd. The
[vertical count](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction)
gives $s_v\ge t_j+2N$. All $N$ new groups use at least
one horizontal mark, and the $b$ witness groups each use two.
With $t_v=0$ every new group uses two. This proves (1).

There can be at most two stars per folded $j$-edge position.
Indeed among the two edges at that position any three
endpoints include antipodes in the slab, forbidden by
diameter four. Two distinct stars giving the same position
must have distance one or four. In particular with three
or more stars, or two at distance two or three, $b\ge2$.
In these cases $u_v=m-25$ requires
$s_v\ge7$ and $u_j\ge5$. It is impossible for $m\le29$
if the same light projection assumptions hold also along
$j$, and is impossible for $m\le31$ when $t_v=0$.

## Two stars at twenty-eight marks

Here is a direct consequence for the
[weighted test](Separated-Stars.md#sufficient-cube-tests).
Two stars cannot have $m=28$ and $F=7$, without any
additional replay at these totals. All aligned projections
are light by the [two-star count](Star-Groups.md#reducing-the-flag-counts),
and the [four-flag cap](Local-Curl.md#result) applies.
All $u_i\le3$, with $u_i\le2$ on an axis splitting the
stars. Their sum is fourteen, so at least two axes have
$u_i=3$. The stars cannot be adjacent by the
[shared-axis bound](#a-four-unit-saving-on-the-axis).
The preceding consequence excludes distance two or three.

At distance four the two constant axes $v,w$ must both
have $u_i=3$, leaving $u_i=2$ on the other four axes.
Project along $v$. Equation (1) forces $b=N=1$ since
$u_j\le3$. The two stars must therefore occupy the same
folded $j$-edge position, which is possible only for $j=w$.
In particular $t_w$ is odd. In fact $t_w=1$ by the
[two-flag cap in this setting](Star-Groups.md#two-marks-force-small-flag-counts).
Since $u_w=3$, the single vertical flag on axis $w$ needs
one original horizontal mark in every one of its
[five boundary groups](Star-Flags.md#axes-at-the-upper-bound).

In each of the four splitting directions this mark must
lie outside original flags, since a flag would supply two.
The only two unflagged marks there are the two star edges.
But a given star can supply at most one of the five groups.
Its reduced vertex on dropping $w$ is not at the folded
flag vertex since the star is unflagged, and can be its
neighbor along only one direction. The two stars cannot
supply the four required groups.
