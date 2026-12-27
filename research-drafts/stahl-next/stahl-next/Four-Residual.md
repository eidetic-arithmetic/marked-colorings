# Four residual labels on a nearly opposite slice

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Tree on a Johnson graph](Johnson-Descent.md#a-tree-on-the-clean-vertices) ·
[Signed capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)

## A slice obstruction

Let $C$ range over the $k$-sets of $2k$ points, $k\ge2$. There
is **no** palette $P(C)$ with the following properties.

* There are $2sk+4$ names. Take disjoint lists $A_i$ of $s$ names
  per point and call the four remaining names residual. For every
  $i\in C$ we have $A_i\subseteq P(C)$.
* Each palette has size $sk+1$ or $sk+2$, called low or high.
  On each exchange the distance is at most $2s+1$. At a high $C$
  and for a fixed arrival $j\notin C$, at most $s$ distinct names
  in total can be gained over all choices of departure.
* Opposite palettes satisfy $D(P(C),P(\bar C))\ge 2sk+2$.

The lists need not be absent at points outside $C$. The argument
uses inclusion only in the displayed direction.

## Reducing the labels to singletons and pairs

Let $H(C)$ be the subset of the four residual names present.
An error at $C$ is a present name of $A_j$ with $j\notin C$.
Opposite palettes have intersection of size at most one, with
equality possible only when both are high. Every error at either
end belongs to this intersection. Consequently there is at most
one error in total across a complementary pair.

Thus a vertex in error is high, with a residual singleton.
Its opposite is high and error-free, with a residual pair
disjoint from the singleton. At a vertex without error $H$
is a singleton at low vertices and a pair at high ones.
In particular $H(C)\ne H(\bar C)$ always.

Use the incidence graph of the singletons and pairs on four
names, joining by inclusion. This is the complete graph on four
vertices with each edge subdivided once. On an exchange with
both ends error-free, the lists use $2s$ changes, so $H$ moves
by a stay or an edge of this graph.

At a vertex $C$ with an error in $A_j$, say $H(C)=\{a\}$,
**all nonconstant steps out of $C$ lie on the same path**
$$
                          \{a\},\ \{a,b\},\ \{b\}.              \tag{1}
$$
Indeed a step without arrival $j$ cannot change $H$. With a clean
end it already costs $2s+1$ on the lists. With an erroneous end
the lists cost at least $2s$, since the old error can persist,
or removing it offsets any saving from the new one. The two
singletons then agree. With arrival $j$, any change of $H$
must gain a new residual name: an end pair without $a$ would
require three changes, whereas a clean end already costs $2s-1$
on the lists. The $s-1$ names of $A_j$ absent at $C$ must also
be gained. This leaves just one possible new residual name $b$
over all such steps by the gain hypothesis. This proves (1),
including when the two ends have errors on different lists.

Use the indicated paths on edges. Each triangle maps to a walk
reducing to a point. Indeed the girth is six, so a nontrivial
walk would need three length-two paths. Every length-two path
has an erroneous endpoint where the other incident length-two
path must be identical by (1). Therefore $H$ lifts to a tree
$T$ of reduced walks. Here we use that Johnson graph walks
reduce by triangles and reversals, as in the
[component proof](Local-Deficit.md#the-component-tree).
Keep only the finite subtree spanned by the lifted readings.
Write $h(C)$ for a lifted vertex.

## Disjoint subtrees on opposite triangles

For each clique of up to three input vertices, take the subtree
spanned by their lifted readings. The subtree for the opposite
clique is disjoint from it. We check this first on the readings
and then on any inserted midpoints.

For $C,D$ in the clique, $H(C)=H(\bar D)$ is impossible.
If $C=D$ this is known. Otherwise the paths on $CD$ and
$\bar C\bar D$ would both have length at least two, since
opposite readings are at Hamming distance at least two
when both have size one or both have size two, and at least
three when their sizes differ. But a length-two step uses
an erroneous vertex with residual singleton. Its opposite
has a pair and cannot lie on a length-two step.

A midpoint inserted on a length-two step cannot equal any
opposite reading. Indeed choose an erroneous end $C$ of that
step and write $H(C)=\{a\}$. The midpoint is a pair containing
$a$, while $H(\bar C)$ is a pair excluding $a$. Adjacent
pair readings must agree since both are error-free. Finally
if two inserted midpoints coincide, the singleton endpoints
of their two paths are the same two singletons, contradicting
the first test. Disjointness therefore holds already after
projection to the incidence graph.

## Why disjointness is impossible

The clique complex through triangles is connected and simply
connected. Send each vertex to $(h(C),h(\bar C))$. Extend
over edges and triangles into the product of the two subtrees
just described for each face, a contractible set containing
the required earlier images. Do this equivariantly for the
swap of factors: complementary faces are distinct because
$k\ge2$.

This gives a map into the union of products of disjoint cells
of $T$. That space retracts equivariantly to a graph. Root
$T$, giving each edge the depth of its further endpoint.
For disjoint edges $e,f$ collapse $e\times f$ and $f\times e$
together, in decreasing order of the sum of depths. In each
pair choose one edge, say $e$, with further endpoint $u$.
The face $u\times f$ is free, since all other possible incident
squares use deeper edges at $u$. Collapse along it and along
its swap for the other square. These simultaneous collapses
leave the swap fixed-point-free.

Take a path from an input vertex to its complement. In the
graph the image path followed by its swap must reduce to a
point, by simple connectedness of the input. Equivalently
the reduced path is taken by the swap to its reverse. Its
midpoint would be fixed, a contradiction. One can take graph
paths after subdividing at the two images of the endpoints
and homotoping the path relative to its endpoints. This
proves the obstruction.
