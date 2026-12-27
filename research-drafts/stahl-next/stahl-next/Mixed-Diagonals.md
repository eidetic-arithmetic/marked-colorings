# Joining independent changes through mixed pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A reduction to diagonals without antipodality

Color the $m$-sets of $2m$ points antipodally by $h$. Suppose the
coloring on **one** matching cube is quadratic. Use its interaction
graph from [the order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize).
All degrees are even by antipodality. Let $r$ be the number of
components on which the change sum $p_C$ is odd. Then $r$ is odd.

**Theorem.** There is a one-change geodesic to a complement if
$r\le7$. The same conclusion holds for arbitrary $r$ under the
[affine hypothesis below](#affine-choices-without-a-complement-rule).
The colors outside this matching cube can be arbitrary in the first
assertion.

Indeed the cube coloring is a sum modulo two of functions on the
separate components. Each of those functions changes by its $p_C$
under complementing all coordinates of that component. Use the order
lemma to take a monochromatic geodesic in each component with
$p_C=0$ and a one-change geodesic in each with $p_C=1$. In the
latter components put the change last by rotation, appending the
removed prefix complemented. Reserve the last pair in each.

Now make all the unreserved exchanges, leaving a monochromatic
prefix with $r$ pairs outstanding. **Either orientation of each
reserved pair is possible independently with all other terminal
choices fixed.** Indeed in its component reverse and complement
the monochromatic prefix of the one-change geodesic. This switches
the reserved pair throughout, and the other terminal choices are
unchanged since they were all exchanged once. The component color
is reversed. Thus with the other terminal choices fixed, the
reserved pairs form an $r$-cube with checkerboard colors.

In a square of this last cube on pairs $i,j$, one can exchange
both pairs in two Johnson steps via a set taking both points of
$i$ and neither of $j$, or vice versa. Each such intermediate set
has the color of both ends of one diagonal of the square. Call this
diagonal available. Both may be available. No relation between
opposite squares is assumed.

It now suffices to reach a complement on this $r$-cube using every
direction once, with steps on available diagonals and **one**
ordinary flip anywhere. Indeed choose the original prefix to end
at the resulting initial orientation. Each diagonal lifts to two
monochromatic exchanges, each point used just once, and the sole
ordinary flip changes color. The same reduction works for any
sum of component functions with constant complement differences
and geodesics attaining those differences.

## Seven directions

In every odd dimension through seven the required route exists for
**any** choice of at least one diagonal per square. Keep exactly
one in each. For a cube vertex $x$, form a graph $G_x$ on the
directions by putting $ij$ in $G_x$ if $x,x^{ij}$ is the chosen
diagonal. Superscripts indicate flips. Then $ij$ has the same
status at $x$ and $x^{ij}$ and the opposite status at $x^i,x^j$.

In dimension one take the ordinary flip. In dimension three use
any chosen diagonal and then the remaining flip. In dimension five
the average number of edges in $G_x$ is five, so some $G_x$ has
two disjoint edges. Indeed an intersecting family of pairs is in
a star or a triangle. Use the two diagonals with $x$ as midpoint,
then the remaining flip.

For dimension seven, given a graph $G$ on the directions write

* $D(G)$ for the number of ordered pairs of disjoint edges,
* $C(G)=\sum_T |E(G-T)|$ over independent triples $T$,
* $P(G)$ for the number of triples inducing exactly two edges,
* $n_j(G)$ for the number of vertices of degree $j$.

All expectations below are over a uniform cube vertex. Suppose
there is no route. Consider any two consecutive chosen diagonals
on disjoint directions ending at $y$, with three directions $T$
unused. Then $T$ is independent in $G_y$, since otherwise one can
append a diagonal and the remaining flip. For $T=\{i,j,k\}$ the edge
$ij$ is also absent at $y^k$, since otherwise one can append the
flip first and then the diagonal. This holds for every ordering.

Count the two-diagonal paths by midpoint, obtaining $\sum_x D(G_x)$.
At each end $y$ and for a given unused $T$, the last edge lies
in $G_y-T$ and determines the first two directions as the remaining
pair outside $T$. Therefore
$$
                        \mathbb E D\le\mathbb E C.                \tag{1}
$$
Call $(y,T)$ eligible if the stated absences at $y$ and its three
neighbors hold. In a three-cube on $T$ containing one eligible
vertex, an edge $ij$ of $G_{y^S}$ is present exactly when $S$
contains just one of $i,j$, for any $S\subseteq T$. Thus the
three-cube has two eligible vertices and six vertices at which
$T$ induces exactly two edges. Summing over three-cubes, the
number of eligible incidences is at most $\sum_x P(G_x)/3$.
Each admits at most six choices of last edge, giving
$$
                        \mathbb E D\le2\mathbb E P.              \tag{2}
$$

The following inequality holds for every graph on seven vertices.
The [short integer check](mixed_diagonals.cpp) tests all
$2^{21}$ labeled graphs, representing each pair by the two bits
of its endpoints.
$$
  3D-C-4P\ \ge\
  20+30(n_6-n_0)+30(n_5-n_1)+20(n_4-n_2).                       \tag{3}
$$
For each direction $i$, passing from $x$ to $x^i$ complements its
incident edges in $G_x$. Hence the three differences on the right
of (3) each have mean zero. This contradicts (1) and (2).

The position of the ordinary flip matters. For example partition
seven directions into parts of sizes five and two. Choose diagonals
at even cube vertices for the pairs within the five and at odd
vertices for all other pairs. Neither parity class has a matching
of size three among its available directions.

## Affine choices without a complement rule

For arbitrary odd $r$, partition the directions into parts differing
in size by one. Suppose for each crossing pair $e=ij$ we can select
an available diagonal by specifying its checkerboard color as an
affine function of the bits outside $e$. Equivalently there are
sets $S_e$ containing $e$ and constants $b_e$ such that the
diagonal at $x$ is available whenever
$$
                       \sum_{i\in S_e}x_i=b_e .
$$
There is **no parity requirement** on $|S_e|$.

Use the [matching construction](Affine-Diagonals.md#building-the-matching)
for the rows $S_e$, leaving one direction $z$ unpaired. The only
use there of even row sizes was to exclude selected rows containing
$z$ in a dual obstruction. Here we obtain this exclusion by
including the singleton $\{z\}$ as a step in the order. Give that
step a zero row and zero right hand side. For all steps put
$V_{ef}=|S_e\cap f|\bmod2$, taking $S_{\{z\}}=\varnothing$.
The diagonal of $V$ is zero.

By the [order theorem](Affine-Orders.md#order-theorem), allowing
the initial bits to vary as well, it suffices to exclude every
nonempty selection of pair rows with zero sum whose indicator
$a$ makes $\operatorname{diag}(a)V$ symmetric. Indeed varying
the initial bits includes all the columns of $V$, and a dual
vector supported just on the singleton has a zero demand.
Symmetry against the singleton row excludes every selected row
containing $z$. The matching construction therefore applies
unchanged. Its fixed components have independent row sums and
all other components were excluded by a one-way arrow or a
row containing the final unused point. This proves the claim.

## Replay

~~~sh
g++ -O3 -std=c++17 mixed_diagonals.cpp -o /tmp/mixed-diagonals
leancap-run /tmp/mixed-diagonals
# 2097152 graphs, minimum 20
~~~
