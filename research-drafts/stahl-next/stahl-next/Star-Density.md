# The weighted cube bound for seven or more stars

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [weighted matching-cube setting](Exclusive-Flags.md#three-sufficient-cube-inequalities),
suppose any two vertices in $A$ have distance at most four.
Write $a=|A|$. If $a\ge7$, then
$$
                       m+\tfrac23F\ge31+\tfrac53a.
$$
No flag meets $A$, every star edge is marked, and each opposite
vertex has a marked edge that does not meet $A$.

## Low-minority coordinates

Write $e=e(A)$ for the number of edges in $A$. The $6a-e$
star marks and at least $\lceil a/2\rceil$ external marks at
the opposite vertices are disjoint. Both sets are disjoint
from the flag marks, since no flag meets $A$ or its opposite.
Thus
$$
               m\ge6a-e+\lceil a/2\rceil+2F.                 \tag{1}
$$
This gives the claimed bound for $a\ge9$ by the
[edge estimate](Full-Star-Slabs.md#two-six-cube-consequences).

For direction $i$, let $b_i$ be the smaller of its two
section sizes in $A$. A low-minority direction means
$b_i\le1$. On the six-cube let $K$ be the adjacency
operator, $B$ opposition, and $f=1_A$. The distance
assumption gives $\langle f,KBf\rangle=0$ in uniform
measure. The odd Fourier levels contribute half of
$\langle f,Kf\rangle=2e/64$. Their eigenvalues are at
most zero after level one. The first-level coefficient
in direction $i$ has absolute value $(a-2b_i)/64$, giving
$$
                       e\le\frac1{16}\sum_i(a-2b_i)^2.       \tag{2}
$$

If $a=8$, violation would give $8F\le3e-24$ by (1), so
$e\ge8$. Equation (2) gives one low-minority direction
for $e\ge8$ and two for $e\ge10$: without one its
upper bound is six, and with at most one it is nine.
Since $e\le12$, we have $F=0$ for $e\le10$ and $F\le1$
otherwise. There is a low-minority direction with no flags.

If $a=7$, violation gives $8F\le3e-11$. Thus $e\ge4$,
and $F=0$ for $e\le6$, $F\le1$ for $e=7,8$, and
$F\le2$ for $e=9$. The maximum $e$ is nine by cube
edge isoperimetry. With zero, one, or two low-minority
directions, (2) gives respectively $e\le54/16$, $94/16$,
or $134/16$. Again there is a low-minority direction
without flags.

## Projecting the selected direction

Project this unflagged direction $v$ with zero vertical
bits. No group can spend positive price, so the combined
slab price is at most $m-s_v$. There are at least
$a-b_v$ vertical marks because at most $b_v$ original
stars share a vertical edge.

In either slab let $X$ be the projected set of original
stars, of size $k$. Its marked incident edges number
$5k-e(X)$. An opposite pair among these edges can only be
supported at tips of $X$ at distance four: the tips cannot
be opposite because their original distance is at most
four. Each such pair of tips can support at most one pair
of opposite incident edges. The price therefore pays
at least
$$
            5k-e(X)-\bigl|\{\{x,y\}\subset X:d(x,y)=4\}\bigr| .
$$
The two subtracted counts together are the internal
edges of the image of $X$ in the folded five-cube.
For $k=6,7,8$ their maxima are at most $7,9,12$ by the
[folded spectral bound](Flag-Price.md#applying-the-prices-in-all-six-directions),
using parity of the boundary size. The resulting lower
prices are respectively $23,26,28$.

Both slabs are light in any purported violation. If a
projected direction were heavy, the
[vertical mark count](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction)
would give $s_v\ge14-F\ge12$. The large slab pays at
least 23 and the other at least eight from the 16-mark
minimum. Thus $m\ge43$, already too large when $a=7$.
For $a=8$ the large slab pays at least 26 and
$s_v\ge13$, giving at least 47, also too large.

When $a=8$, the split $8+0$ gives
$m\ge28+12+8=48$. The split $7+1$ gives
$m\ge26+13+7=46$, using the
[full-star slab price](Full-Star-Slabs.md#result).
When $a=7$, the split $7+0$ gives $m\ge26+12+7=45$.
The split $6+1$ gives $m\ge23+13+6=42$,
which suffices if $F\ge1$.

It remains to exclude the equality $a=7$, $F=0$,
$m=42$ in a $6+1$ split. Here $s_v=6$, so every
vertical mark meets a tip of $A$ and the minority tip
shares its vertical edge with a majority tip. The
reduced marked centers are exactly the six majority
tips. Each new flag group requires marked centers on
its two opposite reduced edges. The only way is a
distance-four pair of majority tips, since there are
no reduced antipodes among them. All new flags occur
in both slabs because all original flags vanish.

The larger slab of stars pays exactly 23, so the bound
from its star-edge set forces $e(X)+D_4(X)=7$, where
$D_4$ counts tip pairs at distance four. The other slab
has a full star and price 13. Its 18-mark minimum
therefore requires at least five flags, so $D_4(X)\ge5$.
Thus $e(X)\le2$ and the original set $A$ has at most
three internal edges, counting the one vertical edge
to the minority tip. This contradicts $e\ge4$.

## Six stars

For $a=6$ the same argument covers configurations with a
constant coordinate and all cases with at least two flags.
An external mark can cover two opposite tips only if they
form an edge. The edges used to cover two tips can be
chosen as a matching. Writing $\nu(A)$ for the maximum
matching size of the induced graph, this strengthens (1) to
$$
                       m\ge42-e(A)-\nu(A)+2F.                \tag{3}
$$

Even (1) gives $8F\le5+3e(A)$ under a violation, and
$e(A)\le7$. Thus $F\le3$. If all stars lie in one slab along
$v$, that slab has price at least 23. Also $s_v\ge6+2t_v$,
since its six star marks are unflagged. The aligned price
upper bound and a light other slab give $m\ge23+12+6=41$.
If either slab is heavy, its source axis has at most
$F-t_v$ flags, so $s_v\ge14-F+t_v$. The other slab still
has price at least eight. Then
$$
           m+\tfrac23F\ge23+8+14-F-t_v+\tfrac23F
                      \ge45-\tfrac43F\ge41 .
$$

Suppose no coordinate is constant. If $e(A)\ge5$,
the Fourier estimate (2) gives at least five low-minority
coordinates. A vertex outlying in a low-minority coordinate
is unique there. It is either isolated or a leaf joined
to the core of vertices on the majority side in every
low-minority coordinate. A vertex outlying in two or more
such coordinates is isolated. With five low-minority
axes the core has at most two vertices. If the five
minority positions belong to at most four vertices, one is
isolated, giving at most three leaves plus one core edge.
If they belong to five vertices, five edges would require
five leaves on a single core vertex, making the remaining
coordinate constant. With all six axes low-minority the
core has at most one vertex and there are at most four
leaves. Thus $e(A)\ge5$ requires a constant coordinate.

If $e(A)=4$ and no coordinate is constant, (2) gives at
least four low-minority coordinates. If the minority
positions belong to at least four vertices, there are too
few core vertices to match all the outliers. If they
belong to at most three vertices, some outlier is isolated.
Thus $\nu(A)\le2$. Equation (3) now gives the claimed
bound whenever $F\ge2$, both for this case and for
$e(A)\le3$.

The remaining six-star cases have no constant coordinate,
$e(A)\le4$ and $F\le1$.

## The refined weight for six or more stars

The refined target $m+\tfrac45F\ge32+a+e(A)/4$
holds for $a\ge6$. For $a\ge7$ this follows from the
third bound above, since
$e(A)\le(a/2)\log_2 a\le8a/3-4$ on $7\le a\le32$.
At $a=6$, the third bound already handles a constant
coordinate or $F\ge2$.

Suppose $a=6$, no coordinate is constant, and $F\le1$.
Then $e\le4$. For $F=0$ and $e\le1$, (3) suffices.
For $F=1$ and $e\le3$, (3) gives at least $38.8$, above
the target. The remaining cases have $m\le38$ and a
low-minority coordinate $v$ with $t_v=0$. In the $F=1$ case
there are at least four low-minority coordinates since
$e=4$. The split is $5+1$ because the coordinate is not
constant.

The large slab pays at least 20 by the folded star price
and the other at least 13 by its full star, when light.
A heavy projection would need $s_v\ge14-F\ge13$ and
still pay at least $20+8$, already impossible. Thus
$m\ge33+s_v\ge38$, with equality throughout. The
vertical direction has just five marks, so the minority
tip shares its vertical edge with a majority tip. The
marked reduced positions are exactly the five majority
tips. New flag groups can only arise from distance-four
pairs of those tips. Their number is at most $5-e(X)=6-e$,
since the folded five-set has at most five internal
edges. Consequently the small slab has at most four
flags if $F=0$, or at most three if $F=1$ and $e=4$.
Its price of thirteen and the 18-mark minimum require
at least five flags, a contradiction.

## Five stars in a common slab

Suppose $a=5$ and the tips all lie in one slab along $v$.
The refined inequality holds in this case. A violation
has $F\le3$ by (1) and $e\le5$. The slab of stars has
price at least 20. Its folded set of five vertices has
at most five edges: a triangle-free graph on five vertices
with more edges would be $K_{2,3}$, and two vertices in
the folded five-cube have at most two common neighbors.
The marks along $v$ include five unflagged star marks.

Take the internally consistent orientations from the
[price projection](Flag-Price.md#orienting-the-flags).
If a projected direction has seven or more flags, the
[vertical count](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction)
gives $s_v\ge14-F+t_v$. The other slab pays at least
eight from the 16-mark minimum, so
$$
            m+\tfrac45F\ge20+8+14-F-t_v+\tfrac45F
                         \ge42-\tfrac65F\ge38.4 .
$$
This exceeds the target $37+e/4$. With two light slabs,
$m\ge20+12+s_v-2t_v\ge37$. Thus $F\ge2$ suffices,
as does $F=1$ with $e\le3$ or $F=0$ with $e=0$.

If $F=0$ and $m=37$, then $s_v=5$ and the smaller
slab pays twelve. The reduced vertical positions are
exactly the five tips. Every new flag group needs a
distance-four pair of those positions. The smaller slab
needs at least four flags, hence $e\le1$ by the folded
five-set bound. With $e=1$, there are precisely four
distance-four pairs. The small slab has 16 marks and
two flags on each of two directions: the flag counts
must be even, and five tips supply at most two groups
in any fixed direction.

The four distance-four edges and the single ordinary
edge on the five tips form a four-cycle and a pendant
edge. Indeed a graph of girth at least four with five
edges on five vertices has a cycle, and the only cycle
cannot use the unique ordinary edge, which flips the
parity of the tip. The four-cycle uses the two folded
directions of the flag groups. As a cycle of physical
distance-four edges its directions flip all but one bit
each, so any horizontal coordinate splits its four
vertices two and two.

By the [five-cube width bound](Flag-Equality.md#four-marks-on-each-live-axis)
one horizontal direction $j$ is absent from the small
slab. No original horizontal curl in that direction is
possible in the small slab, and the absence of flags
then excludes its opposite curls in the large slab.
Nor can there be a nonzero $v,j$ curl, since with zero
flags it would supply a new flag group in $j$. Project
along $j$ with zero vertical bits. The zero curls need
no repairs. There is a star on each side by the four-cycle
split, giving at least 36 marks in the two slabs. But
$s_j\ge3$ from the five original tips and $m=37$, a
contradiction.

The only other possible violation with $F=0$ has $e=5$
and $m=38$. Then $D_4=0$ for the five tips and $s_v\le6$.
With five vertical marks no new group is possible, so
the smaller slab pays at least sixteen, too much.
With six the smaller slab pays twelve and every new
group uses the one extra vertical mark. Each direction
therefore has at most one flag, impossible by evenness.

For $F=1$ a violation requires $e\ge4$ and $m=37$,
so the slab prices are 20 and 12 and $s_v=5+2t_v$.
If $t_v=0$, there is room for at most $5-e$ new groups
and one original flag, below the four flags needed in
the price-twelve slab. Otherwise the reduced vertical
set is the five tips together with an opposite pair
$p,\bar p$ whose folded vertex is outside the tip set.
The larger slab attains its folded star price, so every
flag there touches a star edge. The pair bits are the
same in both slabs, since all transverse original flags
are zero. Thus each projected flag group is either one
of the $D_4\le1$ groups between tips or an edge from
$[p]$ to the folded tip set. This set has five edges by
the equality for the large slab. An outside vertex has
at most two neighbors in such a set. For a five-cycle
this follows by triangle-freeness. For a four-cycle with
a pendant edge an outside vertex has at most one neighbor
on the cycle: two adjacent neighbors would give a triangle,
and two opposite neighbors already share two neighbors.
Again there are at most three projected flags, a contradiction.

## Five stars with three internal edges

Suppose there is no constant coordinate and $a=5$.
Equation (2) gives $e\le3$. If $e=3$, every coordinate
has exactly one minority tip. Orient each coordinate
so that its minority bit is one. The five tip supports
are mutually disjoint and partition the six coordinates.
The only possible edges join the empty support to a
singleton. Thus after renumbering the axes the five
tips are $0,e_1,e_2,e_3,e_4+e_5+e_6$.

An external mark covers at most two opposite tips, and
here the matching number is one. Thus $m\ge31+2F$ by
the same counting as in (3). A violation of the refined
bound has $F\le2$, with $m\le37$ for $F=0$ and $m\le36$
otherwise. Choose $v$ from the last three directions
with $t_v=0$. In the reduced cube the vertical marks
include the five distinct tip positions. Write $X$ for
the origin and three singleton tips in the major slab,
and $z$ for the weight-two tip in the minor slab.
The star-edge union of $X$ has 17 marks and no opposite
pair. The major slab thus pays at least 17. A heavy
projection needs $s_v\ge14-F$ and pays at least eight
in the minor slab, contradicting $m\le37$ if $F=0$
or $m\le36$ otherwise. Both projections are light,
giving $m\ge30+s_v$.

Among the five mandatory vertical positions there
are neither distance-four pairs nor opposites. An
additional position $y$ that is not opposite to any
of them is at distance four from at most two. For
even weight only the origin and $z$ can qualify.
For odd weight, three qualifying singleton tips
would force $y$ to be all ones, since a weight-three
position cannot avoid all three singleton coordinates.
A new flag group needs a distance-four or opposite
pair of vertical positions, and in a fixed direction
the groups are disjoint on the vertical positions.

If $s_v=5$ the minor slab has at most $F\le2$ flags,
so its 18-mark bound gives price at least 16. Then
$m\ge5+17+16=38$. If $s_v=6$ and $F>0$, the minor slab
has price thirteen, and thus needs at least seven flags
by the [20-mark bound at that price](Full-Star-Slabs.md#result).
There is at most one new group per direction, since
all of them need the one extra vertical position $y$.
Reaching seven flags requires $F=2$ and five new groups.
Then $y$ is opposite to a tip, has distance at least two
from every original reduced tip, and requires one original
horizontal mark on its side of each of the new groups.
These five horizontal marks are outside the original star
marks and outside all original flags. Together with the
extra vertical mark this gives $m\ge27+4+6=37$.

If $s_v=6$ and $F=0$, the minor price is at most 14,
so there are at least four projected flags. Again $y$
is opposite to one of the mandatory positions. All
new flag groups are among the five at that folded
vertex. Switch both vertical bits at the opposite pair,
complementing the flag bits in these groups in each
slab. At most one group becomes flagged and costs at
most two price units over the original horizontal count.
The new combined price is at
most $m-6+2\le33$. But the major slab always pays
17 and the minor slab now has at most one flag and
at least 18 marks, a contradiction.

It remains to consider $s_v=7$, which forces $m=37$
and $F=0$. Both prices are sharp at 17 and 13. Every
new flag touches a star edge in the major slab, since
its star edges contain no opposite pair. There must
be at least seven flag groups. If the two extra vertical
positions form an opposite pair with each other, only
their five incident groups are possible. If neither has
an opposite there are at most five groups from distance
four. If only one is opposite to a mandatory position,
at least five of the seven groups use that folded vertex,
since the other extra position has at most two distance-four
partners among the mandatory positions. Switching both
vertical bits at the first opposite pair removes all five
flags there. Each affected group had two original
horizontal marks, since a loss from any group would
contradict the sharp combined price of 30. Thus the
switch does not increase the price. The minor slab then
has at most two flags, giving price at least 16, a
contradiction. Finally if both extras are opposite to
mandatory positions, neither can produce a group touching
the major star edges if its partner is $z$: the folded
distance from $z$ to each of the four major tips is at
least two. Thus both opposites are to major tips. Every
new flag then avoids $z$ for the same distance reason.
The [unflagged-star bound](Full-Star-Slabs.md#result)
excludes price thirteen in the minor slab.

## A sparse split of five stars

The refined bound also holds if an axis $v$ has a $4+1$
split, its minority tip is isolated in $A$, and its four
majority tips $X$ satisfy $e(X)+D_4(X)\le2$. The five
reduced positions of the tips are distinct and contain
no opposite pair. A reduced distance-four pair among
them comes from the same original slab by the diameter
bound, hence is one of the $D_4(X)$ pairs. In particular
$e=e(X)\le2$.

The major slab pays at least 18 and the vertical axis
has at least five unflagged marks. A violation has
$m\le37$ and $F\le2$ by star and opposite-edge counting.
A heavy projection would give $s_v\ge14-F+t_v$ and
still pay at least eight in the minority slab, giving
$m\ge40-F-t_v\ge36$. If $F=2$, the violation needs
$m\le35$; if $F\le1$ the heavy bound is at least 38.
Thus the projections are light. The minority slab pays
at least thirteen, so $m\ge31+s_v-2t_v\ge36$.

If $F=1$, violation requires $m=36$ and $s_v=5+2t_v$.
Here $e\ge1$ by the outside opposite mark count. Thus
$D_4(X)\le1$. With $t_v=0$ there is at most one new
flag group and one original flag. With $t_v=1$ the
only extra reduced positions are the two lifts of the
flagged folded vertex. There are at most five new
groups there and one from $X$. In either case the
minority slab has fewer than the seven flags needed
at price thirteen.

If $F=0$ and $s_v=5$, there are at most two new flag
groups and the minority slab pays at least sixteen,
contradicting $m\le37$. Otherwise $s_v=6$ and $m=37$,
which is a violation only when $e\ge1$. There is at
most one new group between the mandatory positions
and at most one per direction using the one extra
position. Again the minority slab cannot have seven
flags at price thirteen.
