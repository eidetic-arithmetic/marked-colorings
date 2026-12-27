# Two weighted pairs in every rank

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair the $2k+2$ points, $k\ge2$, and retain the $k$-sets taking
at most one point of each pair. Give nonnegative integer weights
to the endpoints of **any two pairs**, with total $W$, and weight
zero elsewhere. For every positive integer $d$, the price of
$d+e(S)$ on the retained sets is at least
$$
                           W+2d+2.
$$
Equality holds for $1\le d\le k$ by the usual Kneser upper bound
and the marked stars. For $1\le d\le k$ the same price holds on
all $k$-sets with arbitrary weights on **any four points**, by
pairing them together.

For $k\le5$ use the [perfect matching theorem](matching-cube.md#theorem).
We give a winding proof for all larger $k$. The new ingredient is a
[product of two square counts](#two-square-counts-on-a-cube). It works
without choosing a common direction for parallel edges in opposite cubes.

## The four palettes at a vertex

Suppose $W+2d+1$ names suffice. Equalize the weights within each
pair by adding stars at the lighter point, increasing the budget
by the same amount. Write $s,t$ for the two common weights,
$r=s+t+d$ and $N=2r+1$ for the new number of names.

As in [the sign construction](matching-cube.md#from-a-coloring-to-signs),
a vertex of the $(k+1)$-cube chooses one point from each pair
and the retained sets are the edges. Collect the names of incident
edges at each vertex and complete the palettes at opposite vertices
to complementary sets in $[N]$. Indeed edges incident to opposite
vertices represent disjoint sets. Across an edge in a direction of
common weight $u$, the endpoint palettes have intersection of size
at least $r-u$ and union of size at most $r+1+u$, using the opposite
edge too. Their Hamming distance (size of symmetric difference)
is at most $2u+1$.

Let $Q$ be the cube of the other $k-1\ge5$ directions. At each
$x\in Q$ write $A,B,C,D$ for the palettes in the two distinguished
directions, in order $00,10,01,11$. Across every edge of $Q$, each
palette stays fixed or changes by inclusion by one element, between
the two sizes $r,r+1$. We have
$$
 A(-x)=D(x)^c,\qquad B(-x)=C(x)^c.
$$
Within the four palettes at $x$, both diagonal Hamming distances
are at most $2s+2t+2=N-(2d-1)$ by the paths of two steps. Thus
$A(x)$ and $A(-x)$ are distinct, as are $B(x)$ and $B(-x)$.

Call $x$ red if $A(x),A(-x)$ are at distance one, blue if
$B(x),B(-x)$ are at distance one. Either event requires $d=1$.

**The two colors are disjoint. Neither pair of moving palettes can
exchange positions across an edge of $Q$.** To prove both claims,
suppose $x$ is red. The palettes $A,D$ at $x$ are at distance $N-1$.
Both paths through $B,C$ attain their bounds and are shortest,
so $A,D$ have the same size and $B,C$ have the other size, since
each step attains an odd distance. The unique coordinate $z$ of
$[N]$ on which $A,D$ agree is constant throughout both paths.

Suppose first $A,D$ have size $r$. They are disjoint and all four
palettes omit $z$. Thus $B,C$ both have size $r+1$ in $2r$ positions,
so intersect in at least two and have distance at most $N-3$.
If $A(x),A(-x)$ exchanged across a step from $x$ to $y$, the new
$A,D$ would both gain $z$. At $y$ the paths would force $B,C$ to
contain $z$ and have size $r$. This is impossible since they must
be subsets of their old values. The case $|A|=|D|=r+1$ follows by
complementing all four palettes. Interchanging the diagonals proves
the assertion for the second pair.

## Where the winding can occur

Each of the two maps $A,B$ on $Q$ lifts to a tree, as in
[the two-level argument](paired-columns.md#antipodes-in-a-tree).
Indeed the inclusion graph of the two levels has girth at least
six. A square walk, allowing stationary steps, reduces to a point
by cancelling backtracks. Cube walks with fixed endpoints differ
by square moves and backtracks, so the reduced image walk from a
fixed root gives a well-defined lift. Draw the finite subtree used
in the plane with straight edges without crossings.

Write $P$ for one lifted map. Place two tokens at $P(x),P(-x)$ and
interpolate along the edges of $Q$. They never collide. Coincidence
at a vertex and exchange along an edge are both excluded above.
On each square take the winding of the difference vector modulo two.
This gives an antipodally invariant two-cocycle. The angle changes
cancel on the edges of any three-cube when its faces are oriented
as its boundary. Along any path to the antipode followed by its
antipodal copy the winding is odd, since the two halves have the
same change of argument, an odd multiple of $\pi$.

**A square of nonzero winding has token distance one in the tree
at all four vertices.** Each token stays in a closed star of radius
one, since its square walk uses at most two distinct tree edges.
If the centers have distance at least two, contract both paths
toward their centers. Stars of strictly smaller radius are disjoint.
If the centers are adjacent, project both stars onto their common
edge, ordered from the first center to the second. Reversed strict
order at a vertex would put both tokens at the other's center.
From there no step besides remaining fixed is allowed, by the
no-exchange and no-coincidence rules within these stars. Otherwise
the projected order is weak throughout and becomes strict when
contracting the paths to their centers.

It remains to consider a common center. If each token uses at most
one leaf their union lies on an interval and their order is fixed.
If one uses two leaves it visits the center at two opposite vertices
of the square. The other token is at a leaf both times. If this
is the same leaf, the ordered pair repeats across a diagonal and
the two resulting backtracks give zero winding. For two different
leaves the other token must visit the center at both remaining
vertices, proving the assertion.

Tree neighbors project to neighbors of the inclusion graph.
Consequently the cocycle $a$ from $A$ is supported on entirely red
squares and $b$ from $B$ on entirely blue squares. For each, its
value on a filling of a doubled antipodal path is one. The following
lemma gives the contradiction.

## Two square counts on a cube

Let $Q$ be a cube of dimension at least five. Work over $\mathbb F_2$
with cubical chains. Let $a,b$ be antipodally invariant two-cocycles.
Suppose that **no square counted by $a$ shares any vertex with a
square counted by $b$**. On a filling $Z_2$ of any path from a vertex
to its antipode followed by the antipodal path, we have
$$
                           a(Z_2)b(Z_2)=0.
$$

### Mixed four-faces

Call the counted squares red and blue respectively. Any three-face
contains squares of at most one color. Otherwise opposite squares
are the only possibility, contradicting evenness of each count.

In a four-face, label a square by the two signed coordinates it
fixes, viewed as an edge on the eight signed coordinates. For each
color this simple graph has even degrees, by counting in each
three-face. Every edge of one color meets the sign reversal of
every edge of the other color, by vertex disjointness of the
squares.

If both colors occur, their graphs are two sign-reversed triangles.
Indeed take a simple red cycle. The reversal of each blue edge covers
its edges, so it has length at most four. A four-cycle has only two
two-vertex covers, insufficient for a blue cycle. For a triangle
the allowed blue edges are precisely the reversals of its edges.
Even degrees force all three and the same argument applies back.
In particular **all three-faces containing blue squares have a
common vertex**. Their fixed signs are the three labels of the
blue triangle, on distinct coordinates.

### A diagonal chosen one face at a time

Write $\tau$ for opposition and $T=\tau\otimes\tau$. Construct an
equivariant chain map $\Delta$ through dimension four into the
tensor square of the chains of the full cube, carried by the
corresponding face in each factor. Start with $v\mapsto v\otimes v$.
No face through dimension four equals its opposite. Work on one
of each pair, then copy by $T$.

On a positive-dimensional face $F$ choose a vertex $v$. In a mixed
four-face choose a vertex common to all blue-containing three-faces.
Let $P$ send vertices to $v$ and higher chains to zero. Contract
the chains of $F$ to $v$ by a homotopy $h$ preserving every subface
containing $v$. Explicitly, in each coordinate project onto the
endpoint of $v$, one coordinate at a time. At the step for an
unprojected coordinate, send its opposite endpoint to the interval
and the chosen endpoint and the interval to zero, with previous
coordinates projected and later coordinates unchanged. Sum these
operators. Telescoping gives $\partial h+h\partial=1+P$.
Thus $H=h\otimes 1+P\otimes h$ contracts the tensor square to
$v\otimes v$. Put
$$
                      \Delta F=H\Delta(\partial F).
$$
The boundary is $\Delta(\partial F)$ since the latter is a cycle
with zero augmentation in degree zero.

Now $(a\otimes b)\Delta F=0$ on every four-face. Only a mixed
face needs checking. A contribution must come from $h\otimes 1$
on an edge tensored with a blue square in $\Delta(\partial F)$.
Both factors lie in the same three-face containing that blue square.
It contains $v$ and is preserved by $h$, so no red square occurs.

### Evaluating the product

Let $Z_0$ be the initial vertex, $Z_1$ the path to its antipode and
$Z_2$ the stated filling. Extend through $Z_4$ with
$\partial Z_i=(1+\tau)Z_{i-1}$, possible by contractibility. The chains
$$
                  D_i=\sum_{j=0}^i Z_j\otimes\tau^j Z_{i-j}
$$
satisfy $\partial D_i=(1+T)D_{i-1}$ by cancellation.
The same holds for $\Delta Z_i$, with $\Delta Z_0=D_0$.
Inductively choose $K_0=0$ and
$$
           \Delta Z_i+D_i=\partial K_i+(1+T)K_{i-1}
                     \qquad(1\le i\le4).
$$
Indeed the required boundary is a cycle by the previous identity
and $(1+T)^2=0$, and the full tensor square is contractible to
a vertex by the same homotopy as above. The invariant cocycle
$a\otimes b$ kills both terms on the right. In dimension four
it vanishes on $\Delta Z_4$, while on $D_4$ it gives precisely
$a(Z_2)b(Z_2)$. This proves the lemma and the theorem.
