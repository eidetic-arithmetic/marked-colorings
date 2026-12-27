# The symmetric sphere test on nine points is a cut test

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Fix $C$ and $K=O\setminus C$ in the
[sphere parity formula](sphere-parity.md#the-directed-coefficient).
Take a collection of its rainbow pairs satisfying the cancellation
hypothesis of [the four-color test](sphere-colors.md#a-sufficient-condition-for-zero-parity)
and $s=0$. The full collection for $C$ needs only $s=0$.
Suppose all its sides lie in a fixed nine-element ordinary set
$S$. There can be arbitrarily many ordinary points outside $S$.

Color the four-subsets of $S$ by bits. **For some such coloring
the collection is exactly the bichromatic edges of $KG(S,4)$
if its sphere contribution is even, and exactly the monochromatic
edges if odd.** In particular for odd contribution, any graph
of forbidden edges on these vertices must be bipartite. Every
odd closed walk meets the collection an odd number of times,
counting traversals.

## A cut lemma in every rank

On $2r+1$ points with $r\ge2$, weight each edge of $KG(2r+1,r)$
by a bit $w(X,Y)$. Suppose for disjoint $(r-1)$-sets $D,E$
the six edges $(D+i,E+j)$, with $i,j$ distinct among the
three remaining points, have even total weight. Then
$$
                 w(X,Y)=b(X)+b(Y)+c
$$
for vertex bits $b$ and a constant bit $c$.

Indeed, give each edge $XX'$ of the Johnson graph (one exchange)
the sum of the two weights along the path via the unique common
Kneser neighbor $Y$, the complement of $X\cup X'$. Every
Johnson triangle has sum zero. If the three vertices lie in
one $(r+1)$-set they use the same neighbor. Otherwise they
share an $(r-1)$-set $D$ and the assertion is the six-edge
hypothesis with $E$ the complement of their union.

These Johnson weights are differences of vertex bits. Fix a
base vertex and work outward by graph distance. At distance
$t$ the neighbors one step nearer are obtained by removing
one of the $t$ points outside the base and restoring one of
the $t$ missing points. These choices form a connected grid
under changing one choice, so triangles give the same bit
through every nearer neighbor. Adjacent vertices at equal
positive distance have a common nearer neighbor. If exchanging
outside points, replace the differing point on either side
by the same missing base point. If exchanging base points,
restore both by removing the same outside point. A triangle
therefore verifies their edge too.

Add $b(X)+b(Y)$ to the original edge weights. At each $Y$
all incident weights now agree, since any two neighbors
differ by one exchange. The Kneser graph is connected by
the two-step paths just used, proving the lemma.

## Identifying the constant

Use the collection indicator for $w$ with $r=4$. The six-edge
hypothesis is exactly $s=0$. The symmetric
[ordered-triple formula](sphere-parity.md#a-cochain-on-the-octahedron)
is linear in such indicators, taking any one orientation per
edge and counting interlacing unordered pairs of triples with
odd directed coefficient. This is independent of the
orientation even for auxiliary edge sets without palettes.
For a fixed triple on the first side, an interlacing triple
on the other side must take one point in each of its three
cyclic gaps. The four opposite points either miss a gap or
split as $2,1,1$, giving zero or two choices. Reversal thus
toggles an even number of contributing pairs.

A vertex star has value zero. Orient its edges outwards.
For each triple of the vertex and each opposite triple there
are two completions in the opposite five points. Hence the
directed coefficient vanishes. Cuts are sums of stars.
All edges avoiding a fixed ninth point on both sides represent
the constant one plus a cut, by coloring according to membership
of that point. On these eight points orient each complementary
split with the side containing the first point first. The
directed coefficient on two disjoint triples is odd exactly
when neither contains the first point. Indeed the remaining
two points can be distributed in two ways and precisely one
works in that case. There are seven interlacing unordered
pairs on the other seven points, one per six-set. Thus the
constant one has value one. This proves the theorem.

## Mixed traces of different names

Suppose the contribution is odd. Consider any mixed site
inside $S\cup T$ using a name of $K$, with ordinary trace $D$.
It cannot have $D$ contained in either side of a collection
edge $XY$, since $P(X)=P(Y)=K$. If it misses one side,
say $X$, its name must be the index of the unique point of
$S\setminus(X\cup Y)$. Indeed every other index has a witness
$X+u$ with $u$ outside $S$, disjoint from the site.

A singleton trace is impossible. Its point would have to be
omitted by every edge, reducing to
[eight points](mixed-thirteen.md#consequence-for-the-three-name-obstruction).
For two traces $D,E$ using **different** names of $K$, write
$a=|D|\le b=|E|$ and $i=|D\cap E|$. The following triples
are impossible:
$$
 (2,2,0),\ (2,2,1),\ (2,3,0),\ (2,3,1),\ (2,4,1),\ (3,3,1).
$$
In particular if two different indexed names occur on pairs
they occur on the same pair, and a triple using a different
indexed name from a pair must contain it.

For the finite check run `python3 -B sphere_nine.py`.
The [checker](sphere_nine.py) takes the first $a$ points
and $b$ consecutive points overlapping them in $i$, sufficient
by relabeling. Among the 315 Kneser edges forbid an edge if
either trace is contained in a side, or if each trace misses
some side. In the latter case the two names would have to be
the same index. Breadth-first two-coloring detects an odd
cycle in the forbidden graph in all six cases.

The [mixed-site theorem](mixed-thirteen.md#theorem) requires
some indexed name on every eight points of $S$. It does not
by itself give two different names, or an odd cycle of
forbidden edges. The cut test still needs this extra input.
