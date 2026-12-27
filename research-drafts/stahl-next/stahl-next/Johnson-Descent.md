# Correcting errors through the links of the Johnson graph

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An exact bound from descent

On the $n$-subsets of $2n$ points take $N$ binary labels, all
opposite at complements, with Hamming distance at most $2s+1$
on every exchange. Here $n\ge1$ and $s\ge0$ are integers.
Designate $s$ labels at each point, all lists disjoint.
For a point $i$ write $e_i(X)$ for the vector of errors in its
designations relative to signed indicators of membership of $i$.
The signs are arbitrary and fixed. Write $F$ for the remaining
labels.

Let $E(X)$ consist of the points with at least one error at $X$.
Suppose the following holds on every exchange $Y=X-a+b$.

> If $a$ or $b$ belongs to $E(X)$, then $|E(Y)|<|E(X)|$.

The condition is imposed in both directions. Then
$$
                          N\le 2sn+1 .
$$
The bound is sharp by taking the designated indicators themselves
and one arbitrary additional opposite bit. No estimate on the mean
number of errors is needed. A single point can carry several errors,
and an exchange correcting errors can change several extra labels.
For instance the first two conditions of the
[one-matching theorem](Correct-All.md#an-exact-bound-on-one-matching)
on every exchange imply the displayed hypothesis. The argument
here uses the whole Johnson graph.

We also allow **any** pointwise tests $T_i$ on the individual
vectors $e_i$ and take $E(X)=\{i:T_i(e_i(X))=1\}$. In this version
require descent as above and the following coverage property.

> If the two moving points avoid $E(X)\cup E(Y)$, all their
> designated labels change.

The nonzero vector test has this property. In particular, for
$N>2sn+1$, every choice of tests satisfying coverage forces
an exchange **touching a flagged point at the start and failing
to reduce the number of flagged points**.

## The clean graph

Call a vertex clean when $E$ is empty. A clean vertex exists by
minimizing $|E|$, since any flagged point can be exchanged. The
clean graph is the induced subgraph on these vertices. It is
invariant under complementation since each $e_i$ is unchanged.

The target graph is the Hamming cube of the labels $F$. In walks
in this graph erase stays and cancel successive traversals of the
same edge in opposite directions. Use equality after reduction
for walks with fixed endpoints. Reduction is unique, for example
by reading in order and canceling against the last surviving edge
whenever possible. Equality is preserved by adjoining walks at
either end.

On any exchange whose moving points avoid both flagged sets,
$$
        D(F(X),F(Y))+|E(X)\mathbin{\triangle}E(Y)|\le1 .       \tag{1}
$$
Indeed the moving designations use $2s$ changes. Each remaining
test that changes needs a change of a separate nonmoving label.
In particular $F$ maps every clean edge to an edge or a stay.
Every clean triangle reduces to a point since the target is
bipartite.

Every clean four-cycle also reduces to a point. A chord splits
it into two triangles. Otherwise it has the form
$$
  x,\quad y=x-a+b,\quad w=x-a-c+b+d,\quad z=x-c+d,\quad x
                                                               \tag{2}
$$
with four distinct exchanged points. This follows by comparing
the two neighbors of $x$, and then their common neighbor at
distance two from $x$. A nontrivial image would be a Hamming
square alternating two extra bits. Every step would use all
$2s$ moving designations and exactly that extra change. Both
diagonals of the full lists would have distance $4s+2$. The
[common neighbor argument](Complete-Fold.md#the-last-square)
excludes this. A vertex such as $x-a+d$ is adjacent to all four
vertices. Its list must then have distance $2s+1$ to every
corner, impossible since consecutive corner lists are at odd
distance. This common neighbor can itself have errors.

## Adding a vertex by way of its earlier neighbors

Add the other vertices in order of increasing $|E|$, breaking ties
arbitrarily. At each stage use the induced graph on all vertices
present. We will assign each new vertex a target vertex and each
edge an oriented target walk between the assigned endpoints,
using the reversed walk in the other direction. The requirement
is that all triangles and four-cycles reduce to points. The clean
edges and their images will remain unchanged.

At a new vertex $x$ write a neighbor as a cell $(a,b)$ for
$x-a+b$. The earlier neighbors form a subset of a rectangular
array with adjacency within rows and columns. By descent every
flagged point of $x$ supplies an entire row or an entire column
of earlier neighbors. In particular this graph is nonempty and
connected. This also proves that the clean graph was connected,
since adding such a vertex preserves the number of components
and the final Johnson graph is connected.

In the earlier-neighbor graph every closed walk has trivial
image. To see this, project to a full row, keeping the column,
or use the transposed argument for a full column. A step within
a column projects to a stay and the comparison uses a triangle
or a cancellation. A step within a row compares to its projection
by a rectangle or equality. These triangles and rectangles are
already present, and the full row is a clique.

Choose the image of $x$ to equal that of any one earlier
neighbor. For each earlier neighbor $y$, use as the walk from
$x$ to $y$ the image of a path in the earlier-neighbor graph
from that chosen neighbor to $y$. It follows that **the image
of $y,x,z$ agrees after reduction with that of any path from
$y$ to $z$ in the earlier-neighbor graph**. In particular every
new triangle has trivial image. When a full row or column is
used, such a path can always be chosen of length at most three.

## Checking the new squares

Only chordless squares (2) with $y,w,z$ earlier than $x$ need
attention. If either cross neighbor $x-a+d$ or $x-c+b$ is
earlier, it splits (2) into four triangles. Otherwise none of
$a,b,c,d$ is flagged at $x$, by descent on those two exchanges.
Also $a,b$ cannot be flagged at $y$, nor $c,d$ at $z$, since
that would place $x$ strictly earlier. Thus (1) applies on
both steps out of $x$.

**A flag persists.** Suppose some $i$ is flagged at both $x$ and
$y$, interchanging $y,z$ if necessary. Write the sets in
complementary coordinates if needed so $i\in x$. This only
transposes the arrays and keeps the prescribed earlier order
on the same vertices. The three vertices
$$
              u=x-i+b,\qquad v=x-i+d,\qquad t=y-i+d
$$
are earlier than $x$. The first two correct at $x$, and the last
corrects at $y$. Replace $y,x,z$ by the earlier-neighbor path
$y,u,v,z$. Its comparison with $y,w,z$ uses just the earlier
triangles
$$
                     yut,\qquad uvt,\qquad ytw
$$
and the earlier four-cycle $t,w,z,v,t$. Thus the square has
trivial image.

**No flag persists.** By (1) there is exactly one flagged point
at $x$, both $y,z$ are clean, and $F(y)=F(x)=F(z)$ for the
original lists. The assignment of a target vertex to $x$ need
not equal $F(x)$. Its earlier-neighbor path between $y,z$ can
be taken in at most three steps through the full row or column
of the one flag. All vertices on that path are clean by strict
descent. Its image is a closed target walk of length at most
three after erasing stays, hence trivial.

If $w$ is clean, the walk through $w$ is trivial for the same
reason. Otherwise $w$ was added earlier with just one flag.
When it was added, $y,z$ were already present and its own full
row or column consisted entirely of clean vertices. The same
length-three comparison therefore gives a trivial walk through
$w$. This settles the case of two opposite corners with errors
and completes the extension.

## A tree on the clean vertices

Every closed walk in the full Johnson graph now has trivial
image. For a direct proof, order the vertices afresh by distance
from a fixed root, breaking ties arbitrarily. At a vertex $x$
other than the root, the closer neighbors occupy the rectangle
with removed point outside the root and added point in the root.
Every neighbor at the same distance shares a row or column with
this nonempty rectangle. Thus the preceding neighbors are connected.
Remove each visit to the latest vertex of a walk by replacing
the two incident steps by a path among its preceding neighbors.
This preserves the reduced image by the triangle comparisons.
Iteration reduces the walk to a point.

In particular the original map on the connected clean graph
lifts to a tree. Fix a clean basepoint and record the reduced
target walk to each clean vertex. By the preceding paragraph this is
independent of the path. Adjoining or removing a last step defines
the tree of reduced walks. The recorded vertices form a finite
connected subtree, since adjacent clean vertices have equal or
adjacent lifts. Distance between lifts is the length of the
reduced image of any clean path between the two vertices.

Complementation preserves this distance since it complements
$F$ on the clean graph. It therefore induces an isometric
involution of that subtree. Removing all leaves repeatedly,
stopping at one vertex or one edge, gives a vertex taken to
itself or a neighbor. Its target pattern and the complementary
pattern have distance at most one. Hence $|F|\le1$, as required.

Only the clean map has to respect complementation. All the path
choices at vertices with errors were auxiliary, and can break
that symmetry.

## A form for other targets

The extension proof also gives the following criterion for any
graph target. Take sets $E(x)$ satisfying the same descent, and
map the clean graph by edges or stays, with all its triangles
and four-cycles reducing to points. Assume the target has no
triangles. For an unclean $x$ and an earlier neighbor $y$ with
the moving points outside $E(x)$, require either
$E(x)\cap E(y)\ne\varnothing$ or $|E(x)|=1$ and $y$ clean.
In the latter alternative require all such $y$ at $x$ to have
the same image. Then the clean graph is connected and the map
lifts to a tree. Indeed these are precisely the uses of (1)
and bipartiteness in checking new squares. Thus an involution
preserving this graph and the lengths of its reduced image walks
has a clean vertex whose image is at distance at most one from
the image of its partner.

## A necessary obstruction in a marked saving

Consider demand $d+e(S)$ on $KG(2k+2,k)$ with $1\le d\le k$
and nonnegative integral point weights of sum $W$. If one saves
a name from $W+2d+2$, use the
[complementary palette reduction](Beyond-Square-Root.md#the-price-consequence)
and equalize the weights at $s$. It gives opposite binary labels
in dimension $n=k+1$ with exchange bound $2s+1$ and
$N=2sn+2d+1$. The same excess holds after a valid reduction to
a smaller middle layer before equalization.

Thus on **every** such reduced palette, for **every** assignment
of $s$ labels to each point with disjoint lists and every choice
of signs, an exchange touching an erroneous point must fail
strict descent. One can include each added point star at its own
point with the correct sign. Those designations never contribute
an error. Only the designations for the original weight need to
be tested in that case. The same obstruction holds for any
coarser system of tests satisfying coverage.

The hypotheses do not follow merely from an upper bound on the
mean error. For instance a single label changed at two opposite
vertices can have very small mean error while affecting a whole
row of exchanges. A next question is whether the edges where
descent fails can be kept in the graph with controlled images,
especially when a lost moving change is paid for by a new error
at a nonmoving point.
