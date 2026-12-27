# Cube edges between two transversal sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An affine one-switch theorem

Color the edges of $Q_d$ by two colors, writing $c_i(x)$ for
the color of the edge flipping bit $i$ at $x$, independent of $x_i$.
An antipodal geodesic flips every bit exactly once.

**Theorem.** If each $c_i$ is affine over $\mathbb F_2$, either
some antipodal geodesic is monochromatic or from **one and the same
vertex** there are two antipodal geodesics, each with one switch,
starting in different colors. In particular if antipodal edges have
opposite colors there is a monochromatic antipodal geodesic in
each color.

The common start lets us interpolate between arbitrary opposite
colors at the ends. The general geodesic questions are discussed by
[Wu and Yang, pp. 1–2](https://arxiv.org/pdf/2607.19276). Their
Theorem 1.1 gives a monochromatic antipodal path under opposite
edge colors, allowing repeated directions.

### Contracting two bits

Fix $i,j$ and $\delta\in\mathbb F_2$. Restrict to $x_i+x_j=\delta$,
replacing the two bits by one. On each parallel $ij$-square require
that the selected diagonal can be traversed in two edges of one color.
Use such a color for the new edge and restrict the other directions.
Both orientations lift, by reversal. Expanding the new edge in any
geodesic replaces one entry of its color word by two copies. Thus either
conclusion about geodesics in the smaller cube lifts, including a common
starting point. This works for **arbitrary** functions $c_i$ whenever
the diagonal test succeeds.

Write $c(x)=b+Vx$, with zero diagonal. If $V_{ij}=1$ and
$V_{ji}=0$, either diagonal works. The two $j$-edges have the same
color and exactly one of the $i$-edges has that color. Use the common
$j$-color on the new edge. All smaller functions are affine. Repeat
until $V$ is symmetric.

### The symmetric terminal problem

Regard $V$ as a graph. In a component $C$ the colors encountered in
order $\pi$, indexed by direction, have the form
$$
        b+Vx+L(\pi),\qquad L_i(\pi)=\sum_{j\text{ before }i}V_{ij}.
$$
By the [symmetric order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
the only restriction, and only when all degrees in $C$ are even, is
$$
             \sum_{i\in C} c_i^{\rm encountered}
                =\sum_{i\in C}b_i+|E(C)|\pmod 2.
$$
This also follows from the [general order theorem](Affine-Orders.md#order-theorem)
since the edge vectors span the even-weight space on a component.

Take all colors zero wherever possible. In each remaining component
take exactly one color one. These components have even degrees, so
complementing all their bits preserves all their edge colors. Rotate
each such geodesic to put its exceptional edge last. To rotate, append
the part removed from the beginning after complementing all its bits.
This may change the start. Now **from that new start** we may also
put the exceptional edge first, by reversing the path and then
complementing it.

Components do not interact. Choose their starting bits simultaneously.
Execute all zero parts, then all one parts. Alternatively execute all
one parts, then all zero parts. If both colors occur this gives the
two required paths, and otherwise we have a monochromatic one. In the
opposite-edge case a one-switch path in the original cube can itself
be made monochromatic by appending the antipode of its first run
after its second run. Take the antipode for the other color.

The proof is constructive. The rank-increase procedure in the symmetric
lemma uses at most $d$ increases, each obtainable by elimination and
reordering in $O(d^3)$ field operations, giving $O(d^4)$ overall
from the affine data. The same conclusion on paths, without the
algorithmic bound, holds whenever repeated diagonal contractions give
an affine instance.

## Emptying one pair

Color the $m$-sets of $2m$ points by $h$, with opposite colors on
complements. Fix **one** perfect matching and one distinguished pair
$w$, with $d=m-1\ge1$ other pairs. An edge of $Q_d$ in direction $i$
specifies the following $m$-set $F$.

* Both points of $i$ occur, and neither point of $w$ occurs.
* On the other pairs use the points specified by the common bits
  of the ends of the edge.

Use $h(F)$ as the edge color. If these functions are affine in each
direction, or can be made so by the contractions above, then **there
is a one-change Johnson geodesic to a complement**. There is no
restriction on the colors of the transversals beyond complementation.
In fact only the two end transversals need opposite colors.

Indeed an edge geodesic from $x$ gives a sequence $F_1,\ldots,F_d$.
Start with the transversal $T$ given by $x$ and either choice on $w$,
and end at $T^c$. Go first from $T$ to $F_1$ by deleting its point of
$w$ and filling the first pair. Between successive $F$'s release the
old point of the current pair and fill the next pair. Finally replace
the last old point by the other point of $w$. Every original point
leaves once and every missing point enters once.

A monochromatic interior works with either initial color. In the other
case choose $T$ at the common starting vertex and take the geodesic
whose first edge agrees with $h(T)$. Its last edge agrees with
$h(T^c)$. This proves the claim and hence excludes a
[marked saving](Cut-Paths.md#an-integer-inequality-on-every-path)
having such a sign restriction.

## The exact obstruction in the next dimension

For an arbitrary two-edge-coloring $c$ on $Q_d$, let $A(x)$ consist
of the possible first colors of one-switch geodesics from $x$ to
$\bar x$. Reversal gives $A(\bar x)=1-A(x)$. Suppose there is no
monochromatic antipodal geodesic and $|A(x)|\le1$ everywhere.
Choose $g(x)\notin A(x)$ with $g(\bar x)=1-g(x)$, possible on each
complementary pair separately.

On $Q_{d+1}$ take $c$ on the last-bit-zero layer, its opposite under
antipodes on the other layer, and $g(x)$ on the joining edges. This
antipodal coloring has **no monochromatic antipodal geodesic**.
Indeed, take such a path and pass to its antipode if needed so the
joining edge ends on layer zero, at $x$. Move all steps before the
joining edge to the end, taking their antipodes. The remaining $d$
steps after the joining edge are now all on layer zero. They are
monochromatic if the joining edge came first or last, and otherwise
have one switch and start in $g(x)$, impossible.

Conversely, a monochromatic antipodal geodesic in layer zero can
always be joined to one of its two end edges in the new direction
in the same color. If $A(x)$ has two elements, choose the path
starting in $g(x)$, prepend the joining edge, then move the last run
to the front under antipodes. This is monochromatic. Consequently
the dichotomy in the theorem for **all** colorings in dimension $d$
is equivalent to the monochromatic geodesic assertion for antipodal
edge colorings in dimension $d+1$. In particular the latter holds
when all but one direction are affine and the exceptional direction
is completely arbitrary subject to antipodality.

A failure of the Johnson assertion has stronger requirements for
**every matching and every empty pair**. Neither alternative may
hold. At any $x$ with $A(x)$ nonempty the two choices on $w$ must
give the same transversal color, opposite to the unique first color.
Thus the obstruction $g$ above can be read from either transversal
wherever it is forced.

## A bound depending on the number of components

Suppose just one transversal cube is quadratic and let $r$ be its
number of components with odd change sum. Use the
[monochromatic prefix with freely oriented reserved pairs](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality).
On the remaining $r$ pairs the transversal colors alternate in
every direction. When $r=1$ one exchange finishes. Otherwise empty
one of these pairs as above, keeping the already exchanged points
fixed. An edge geodesic with $s$ switches on $Q_{r-1}$ gives a
completion with exactly $s+[s\text{ even}]$ changes, where the added
term is one for even $s$ and zero for odd $s$. Indeed choose the
orientation of the emptied pair to agree with the first edge. The
last transversal has the opposite color to the first by oddness
of $r$. No antipodality on intermediate sets in this section is
needed.

In particular one affine or contractible such edge coloring suffices
for one change. With **no assumptions outside the transversal cube**,
[Hollom's geodesic bound](https://arxiv.org/abs/2605.20184) gives
at most $(\pi/2+o(1))\sqrt r$ changes as $r$ grows, independently
of the number or sizes of the other components.
