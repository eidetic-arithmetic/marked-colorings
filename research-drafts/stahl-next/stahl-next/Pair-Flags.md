# Pair flags and a coincidence after conditioning

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Three-target obstruction](Three-Target.md) · [Endpoint comparison](Paid-Slices.md#only-the-endpoint-errors-enter)

## More errors at a moving pair

In the [matching obstruction](Three-Target.md#the-matching-obstruction)
let $E(x)$ be the set of pairs with one or more erroneous designations
at $x$. Use these weaker assumptions instead.

* On an $i$-step at most one end has $i$ in its error set.
* If one end does, the error sets agree off $i$.

Then again $|F|\le2$. Errors in a single list can be arbitrarily
numerous. Even their names and number on a nonmoving pair can change
on a correction as long as its flagged status stays fixed.

Indeed on a good step (clear in its direction at both ends) the
same bound of one applies to nonmoving error bits and extras together.
On a bad step the error **set** toggles just the moving pair, so
$P(x)=x^{E(x)}$ still corrects every flag in any order. We never
need a general bound of two on changes of $F$ in a bad step. In
proving $D(G(x),G(y))\le2$ for $G=F\circ P$, the only remaining
case after the common corrections on a good step is one clear
end and one end with just one nonmoving flagged pair. This pair
has exactly **one** erroneous designation since the step from
the clear end was good. Its correction therefore changes at most
two extras.

The rest of [the square proof](Three-Target.md#restrictions-on-a-square)
applies directly. The raw list argument uses only good steps.
In the exceptional word, if an extra change alternated with a
flag change then the erroneous name on the flagged side would
be constant, since that side already spends its one change on
the extra. In the comparison of intermediate routes, the
omission and addition rules use only the error sets and the
good steps. The path through an erroneous intermediate with a
moving error collapses on its bad side, regardless of the size
of the moving error. This proves the claimed extension.

## Complementary inputs without opposite labels

Keep the pair flag conditions on just one cube and drop **all**
oppositeness hypotheses. Take any number of extra bits. There
are complementary cube corners $x,-x$ with
$$
                   D(G(x),G(-x))\le8 .                         \tag{1}
$$
The correction $P$ uses the flags on this cube only, so the two
clear points in (1) need not themselves be complementary.

### Chains in the two-skeleton

Use mod-two cubical chains. Send the vertices to $G$, the edges
to the paths in [the three-bit proof](Three-Target.md#the-paths-and-their-tags)
and the squares to its indicated fillings, now in the whole
target cube. Choose one path for each clear pair, with no symmetry
condition. The proof of the square restrictions works for arbitrarily
many bits. Each discrepancy of two shortest paths between readings
at distance two bounds their unique plane. A two-plane filling
arises only from two such discrepancies based at the same reading,
so the planes then share a vertex.

We show that on the boundary of every input three-cube the six
fillings add to zero. Their sum $C$ is a two-cycle with at most
twelve squares. Project to any three target coordinates. Discard
a target square unless both of its axes survive. On each input
square retain the projected target squares, removing duplicates.
The square restrictions hold for this assignment.

* Repetitions survive. A surviving plane still comes from a long
  side with both its changes retained.
* If two planes survive, each came from a route with two long
  steps along a diagonal of that plane. Thus all four long steps
  survive.
* If three long steps survive on a square with a nonempty projected
  filling then there were just three originally. Indeed with four
  originally long the required repetition was on a diagonal, and
  this cannot project to a triangle with a stay. Thus in the case
  of three the same edge tags work.

By [the finite lemma](Three-Target.md#no-three-cube-covers-the-six-planes)
the projected cycle misses some square, so is zero. Equivalently,
for each pair $i,j$ of target axes and each other axis $k$, the
squares of $C$ parallel to $i,j$ occur an even number of times at
each of the two values of coordinate $k$. Thus any pair of axes
which occurs must occur at least four times. Two distinct parallel
squares would differ on some other coordinate. If there are fewer
than three target axes the conclusion $C=0$ is immediate.

Suppose some square parallel to $i,j$ occurs. Its two kinds of
edges need other squares to cancel them, involving at least one
further pair containing $i$ and one containing $j$. Since at most
twelve squares occur, there are exactly three axis pairs. Every
used axis must lie in at least two pairs by the same boundary
condition. Hence the pairs form a triangle on three axes. Fixing
the other coordinates, $C$ is a cycle in the boundary of an
ordinary three-cube. We conclude that $C$ consists of two disjoint
three-cube boundaries on the same axes.

Equality at twelve requires all six input squares to have
two-plane fillings, with no cancellations. The two planes of
each share a vertex, so belong to the same boundary. Moreover
**all four corner readings** belong to that boundary, since
each route uses a diagonal of its own plane. Adjacent input
squares therefore use the same boundary, which contradicts the
presence of both. This proves $C=0$.

We have a chain map $L$ to the two-skeleton, zero on dimensions
above two. For each input cell $u$ of dimension at most two,
each vertex of the support of $L(u)$ lies within Hamming distance
$2\dim u$ of the reading at **any** corner of $u$. For a square
each target plane comes from a long side. Its vertices are within
two of the readings at both ends of that side and every corner
is within one input edge of the side.

### The diagonal and the swap

Let $\tau$ flip all input coordinates and $S$ interchange the two
factors of the product target. Use the cubical diagonal chain
map $\mathcal D$ given on vertices by $v\mapsto v\otimes v$ and
on an interval by
$$
             [0,1]\mapsto 0\otimes[0,1]+[0,1]\otimes1 .
$$
Take the coordinate product of these formulas. This commutes with
boundary by the interval formula. In each term $u\otimes v$
the two input faces have a shared vertex, and
$\mathcal D\tau=S(\tau\otimes\tau)\mathcal D$ with the swap now
on input factors. Thus
$$
               H=(L\otimes L\tau)\mathcal D
$$
is a chain map with $H\tau=SH$.

If (1) failed, each target cell pair in the image would be
disjoint. Indeed for $u\otimes v$ as above choose a shared vertex
$x$. A shared target vertex would place $G(x),G(-x)$ within
$2\dim u+2\dim v\le8$ of each other. So $H$ lands in the
subcomplex of pairs of disjoint cells of the target two-skeleton.
Its dimension is at most four, and the swap acts freely on its
cells.

Choose $c_0$ an input vertex and $\partial c_i=(1+\tau)c_{i-1}$
for $1\le i\le5$ in the contractible solid input cube. Put
$D_i=H(c_i)$. We have $D_5=0$ and $(1+S)D_i=\partial D_{i+1}$.
Starting at $B_5=0$, descend from $i=4$ to $0$. The chain
$D_i+\partial B_{i+1}$ is invariant, so equals $(1+S)B_i$ since
the cells are freely paired. At zero this contradicts the
augmentation of one, proving (1).

## A paid part of a matching

Suppose the full palette has $2ms+\Delta$ labels opposite at
complements, with exchange bound $2s+1$ on the middle layer
of $2m$ points. Fix $t<m$ pairs of a complete matching to one
transversal, giving a free cube of dimension $n=m-t$. Designate
$2s$ labels for each free pair and include all remaining labels
in $F$. Assume the two pair flag conditions just on this free cube.
Write
$$
      b=\max_x |E(x)\mathbin{\triangle}E(-x)|
$$
with the paid pairs held fixed. Then
$$
           \Delta\le8+t+b\le8+(2s+2)t .                        \tag{2}
$$
In particular the first bound is uniform in $s$ for flags
invariant under complementing the free part.

Take the pair $x,-x$ in (1). The full complement of $P(x)$
differs from $P(-x)$ in the $t$ fixed pairs and in
$r=|E(x)\mathbin{\triangle}E(-x)|$ free pairs. Both points
agree with the designated comparisons, by clearness and full
oppositeness. Their designated distance is $2sr$, and on the
$2st+\Delta$ additional labels their distance is at least
$2st+\Delta-8$. The exchange bound gives
$2sr+2st+\Delta-8\le(2s+1)(t+r)$, proving the first inequality.
For the second, compare the full complement of $x$ to $-x$
before correcting. They differ only in the fixed pairs, and
each differing flag requires a difference of a designation.
Thus $b\le(2s+1)t$.
