# Short squares with one moving owner

**Jason Gray and Nick Etz** · Eidetic Arithmetic

Research draft with OpenAI Codex assistance in proof, verification and exposition.

[Frequent owners](Frequent-Owners.md#five-and-six-extra-labels) ·
[Joint samples](Deficit-Owners.md#several-roles-at-once) ·
[Cubical chains](Rare-Name-Grid.md#a-grid-lemma)

## The exact dimension needed

The [one-moving-axis proof](One-Moving-Axis.md#filling-the-split-edges)
allows a two-step path between sets of three names to use
four names. Choosing intermediate subsets more carefully gives
a grid of dimension three. Here is the exact general threshold
and a matching example in one less dimension. This applies at
seven and eight extra labels in the [weighted cube problem](One-Moving-Axis.md#the-bound-at-seven-and-eight).

## The short-square lemma

For $b\ge2$ give the vertices of a subdivided $b$-box nonempty sets of
names of sizes at most $b$. Suppose opposite sides in each
direction share no names. Give each edge the length of the
symmetric difference of its endpoint sets. The following
conditions are impossible together.

* All edges have length at most two.
* On each elementary square, each length-two edge has an
  adjacent edge of length zero.

Replace every length-two edge by a shortest two-step path in
the cube of names through a nonempty set of size at most $b$,
using only names of the endpoints. For nested endpoints there
is an intermediate set. For a swap use the intersection when
nonempty, and the union for two singletons. Make the choice
once per edge.

A square has at most two jumps, since three would have a middle
one with no constant neighbor. With one jump the perimeter is
at most four. With two jumps it is at most five, hence at most
four by parity. Thus over $\mathbb F_2$ each square boundary
maps to zero or to the boundary of one square. Inductively
each higher cell has its boundary sent to zero or the boundary
of one cell of the same dimension, by the
[minimum cycle count](Rare-Name-Grid.md#a-grid-lemma).
Fill with zero or that cell. Every name in an image comes from
a source vertex of that cell, by induction starting with the
two-step paths. All image vertices are nonempty of size at most
$b$ by the same induction. The map therefore takes values in
a cubical complex of dimension at most $b-1$. It preserves side
conditions. The [side-preserving chain argument](Rare-Name-Grid.md#a-grid-lemma)
gives the contradiction in dimension $b$.

## One fewer direction is possible

For each $d\ge1$ there are examples on a sufficiently fine
$d$-dimensional grid with at most $d+1$ names at any vertex,
even with every edge of length at most one.

Use an open box cover of the unit cube, open relative to the
cube, of multiplicity at most $d+1$. Each box must avoid
at least one side in each direction. We also require all the
interior endpoints of the intervals in a given direction to
be distinct across the boxes.

To construct the cover, first use closed boxes starting with a
single box on the zero-dimensional cube. At each new coordinate
replace every box $B$ by
$$
           B\times[0,t_B],\qquad B\times[t_B,1],
$$
choosing distinct $t_B$ strictly between zero and one. At a
point in the new cube at most one of its old boxes counts
twice. Thus multiplicity rises by at most one. The side
condition holds for all the new boxes.

Thicken the final boxes to relatively open boxes by small
positive amounts, chosen separately at all interior endpoints
so that these endpoints become distinct in each coordinate.
The side condition persists. No $d+2$ of the closed boxes meet,
and for each such subfamily two intervals in some direction
are strictly separated. There are finitely many gaps to
preserve. This proves the asserted properties of the open cover.

Choose a uniform grid so fine that a step cannot contain two
different interior endpoints in its direction. Name each box
separately and at a vertex take the names of the boxes covering
it. The cover gives nonemptiness, the side condition gives
opposite-side disjointness, and only one box can change on an
edge. This proves sharpness.

## The three-dimensional application

Use the [fixed owner set and projection](One-Moving-Axis.md#one-possible-direction-of-change)
there. The local edge calculation only needs
the same-role part of the joint extraction. In an edge class
let $u,v$ count the errors outside $Q_0$ with owners respectively
in and outside $K_0$. At both ends $u+v\le3$, $u-v\ge1$.
Hence $v=1$ forces $u=2$.

On an edge outside the global $K$, changes to recorded bits
cost nonnegative amounts. With a mobile error on a stationary
axis at one end, losing it costs one if the other end has
$v=0$. If both have $v=1$, their two outside errors cost at
least zero together. The two inside sets of size two must
then agree, by parity. Any distinct new error owned in
$K-K_0$ would give outside cost two. Thus no projected bit
changes on this edge. With two errors on the moving axis
the same parity bounds the inside change by two even though
the outside cost can be $-2$. With just one error on the
moving axis the cost is at least $-1$ and all stationary
changes together number at most two. Otherwise all changes
cost positively.

The [rare projection](One-Moving-Axis.md#why-a-rare-name-remains-after-projection)
has size at most three and is nonempty off measure $O(n^{-19})$.
Use three blocks instead of four in the
[random-grid argument](One-Moving-Axis.md#filling-the-split-edges).
All vertices and all opposite-side pairs pass the same tests
with probability $1-o(1)$. Every length-two edge has a marked
end where the transverse directions are constant. This
contradicts the lemma with $b=3$.

Run `leancap-run python3 -B short_squares.py` here.
The [checker](short_squares.py) treats 1,631 admissible local
edge patterns for the inside sets and the class-specific
outside errors. It checks 111 zero boundaries and 30 square
boundaries after translating the starting vertex to zero
and allowing the two possible changing bits in a closed walk
of length at most four.
