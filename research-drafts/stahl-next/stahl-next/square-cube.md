# Four colors incident to a square

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Color the edges of the $m$-dimensional cube with arbitrarily many
names. At each vertex collect the names on its incident edges.
Suppose opposite vertices have disjoint palettes. For $2\le m\le6$,
**some square sees at least four names on the edges incident to its
vertices**, including edges leaving the square. Four is sharp.

It suffices to prove the lower bound for $m=6$. To add a coordinate,
copy the old coloring in both layers and give each new edge any
name at the corresponding old vertex. Palettes are unchanged.
A square using the new direction sees only the palettes at the ends
of an old edge, contained in an old square. Starting with four
different names on a two-dimensional cube also proves sharpness.

## The price with one marked point

Let $2\le k\le5$. Pair $2k+2$ points, add a singleton $x$ carrying
any integer mark $w\ge0$, and keep only the $k$-sets taking at most
one endpoint per pair. For demand $1+w\mathbf1_{x\in S}$ the price
is **$5+w$**, attained by ordinary coloring and stars.

Choose one name per unmarked set. These sets are the edges of the
$(k+1)$-cube as in the [matching proof](matching-cube.md#from-a-coloring-to-signs).
Opposite vertex palettes are disjoint. A square fixes $k-1$ choices,
so the set consisting of $x$ and their $k-1$ opposites is disjoint
from all sets on edges incident to this square. The four names of
the theorem therefore leave a further $1+w$ names necessary.

At thirteen points this allows arbitrary losses through pairs of
one matching on the twelve ordinary points. It also allows five
arbitrary individual losses. Each site contains at least four
ordinary points. If two such prescriptions share a pair, take that
edge and discard the prescriptions hit. The remaining at most three
sets retain at least three points each and can be hit by disjoint
or shared pairs, as in [the collision proof](thirteen.md#two-or-three-classes-at-a-point).
Otherwise any $s\le5$ prescriptions have union of size at least
$4s-\binom s2\ge2s$, so Hall's theorem suffices.

Consequently in a saving at fourteen points with all weight on
$x$, at **every ordinary center of every class** the exceptions
cannot be hidden by any matching on the other twelve ordinary
points. Delete that center and class to see this. In particular
there are at least six exceptions, and no two ordinary leaves of
a transversal pair star at that center. This statement concerns
the one-point support, with arbitrary mass.

## A rainbow vertex or a rainbow boundary

Suppose no square sees four names. Either some vertex has three
names, or all vertices have at most two. In the latter case some
square has **three names on its four boundary edges**.

To see this last assertion consider the line graph of the cube.
Allow triangles within the edges at any vertex and the four-edge
boundaries of squares as elementary moves, together with backtracks.
Every closed walk reduces. First shortcut successive turns at the
same cube vertex by a triangle. The remaining sequence reads as a
closed walk of cube edges. Adjacent different coordinate flips can
be interchanged by a square move and turns at the two endpoints
using their triangles. Thus equal flips can be brought together and
canceled. Equivalently one may subdivide each cube edge at its
midpoint, replacing each vertex star by the simplex on its midpoints.

If all these elementary cycles use at most two names, lift the
edge names to a plane tree by the [reduced-word construction](winding.md#the-lift).
A cycle on two names reduces by stutters and reversals, so every
elementary cycle lifts into one tree edge or point. For an edge $e$
take the difference between the lifted positions of $e$ and its
opposite. During a line-graph step interpolate both positions. They
cannot collide, since the two pairs of endpoint names belong to
disjoint palettes at opposite cube vertices. Around any elementary
cycle the difference has zero winding. Each position stays in a
segment or point. Two different tree edges meet at most at a common
endpoint, giving a parameter rectangle with at most one corner
removed. For identical edges the parameters keep a strict order.
These regions contract without collision. Thus every closed walk has
zero winding. A path to the opposite edge followed by its opposite
has odd winding since its difference vector negates, a contradiction.

## Six actual names suffice for the finite test

Number vertices by six-bit integers. In the three-name vertex case
choose it as 0, with names $0,1,2$ on the edges to $1,2,4$.
In the other case use vertices $0,1,2,3$ for the rainbow square.
Its repeated name occurs on opposite or adjacent edges. Symmetry
gives the following choices.

| Case | $0$–$1$ | $0$–$2$ | $1$–$3$ | $2$–$3$ |
|---|---:|---:|---:|---:|
| across | 0 | 1 | 2 | 0 |
| corner | 0 | 1 | 2 | 2 |

Keep actual names $0,1,2$ and also **every name at any vertex
of the square $60,61,62,63$**. There are at most three additional
names, numbered from 3 onwards. Collapse all remaining names to
symbol 6. This preserves adjacency of palettes in the sense that
neighboring vertices still have a common name. Each square still
sees at most three symbols. Opposite palettes may now share symbol
6, but cannot share a symbol from 0 through 5. The square at
$60,61,62,63$ never uses symbol 6.

Run `python3 -B square_cube.py` to verify the three contradictions
with the [independent clause checker](local-thirteen.md#certificate-specification).
The [files](local-certificates/) were derived with Glucose 4,
then reduced to the needed clauses and propagation hints. The
checker uses only the standard library.

| Case | Input clauses | Inferred clauses including the empty clause |
|---|---:|---:|
| vertex | 8149 | 4434 |
| across | 5307 | 1032 |
| corner | 7685 | 2744 |

The first 64 rows are vertex palettes. For each vertex in increasing
order append its incident edges going up in one bit, then its squares
going up in two bits, using lexicographic order on the bit indices
from zero. The positive literal for symbol $c$ in row $a$ is
$7a+c+1$. Each edge row must contain some symbol, and any of its
symbols must occur at both endpoints. Each square row must contain
all symbols of its vertices and has size at most three. Vertex rows
have size at most two in the two boundary cases. The remaining
inputs specify the displayed names, exclude symbol 6 at the four
specified vertices and forbid any shared actual name at antipodes.
The checker validates each input by these rules and every inference
by its own sequence of earlier clauses.
