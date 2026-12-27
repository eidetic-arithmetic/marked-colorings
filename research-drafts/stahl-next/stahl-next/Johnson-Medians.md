# Protecting specified coordinates in Johnson walks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Reduction to the marked ground and one extra coordinate

Let $1\le r\le m$. In an antipodally two-colored Johnson graph of
$m$-subsets of a $2m$-set, specify a set $M$ of **$2r-1$ markers**.
There is an antipodal two-coloring of the $r$-subsets of
$M\cup\{\ast\}$ with the following property.

**Every walk to a complement in the smaller graph lifts to a walk
to a complement in the original graph.** The number of color changes
is preserved, as is the number of times each individual marker
participates in an exchange. The lift can insert monochromatic walks
using only unmarked coordinates.

In particular, if the [one-change geodesic question](Cut-Paths.md#relation-to-instability-in-consensus)
has a positive answer at rank $r$ then one can change color only once
in the original graph while using each specified marker exactly once.
The same holds for any smaller set of markers by padding.

Even without a geodesic result at rank $r\ge2$, there is a
one-change walk with
$$
                   \sum_{i\in M}\frac{d_i-1}{2}\le r-2,
$$
where $d_i$ is the number of exchanges using $i$. Indeed the
[odd-degree forest](Johnson-Trees.md#two-walks-for-every-antipodal-coloring)
in rank $r$ has at most $2r-2$ edges and uses the dummy coordinate
at least once. For $r=1$ the single edge in the smaller graph works.
These conclusions do not control the excess on the unmarked ground.

## Component trees and medians

For a two-coloring of any Johnson graph, contract its monochromatic
connected components and discard repeated edges. The result is a
tree. Here is a proof. Closed walks in the Johnson graph reduce to
the constant walk using triangle moves and immediate backtracks.
Fix the initial vertex $X$ and use distance from $X$. An edge joining
two vertices at the maximum distance $d>0$ can be replaced via a
common neighbor at distance $d-1$. If it exchanges two elements
outside $X$, replace them by the same missing element of $X$. If
it exchanges two elements of $X$, use the common union and delete
a common element outside $X$. Now at each isolated maximum, the
neighbors one level down are connected among themselves, since one
can change the deleted element and the inserted element separately.
Triangle moves therefore remove that maximum. This proves the
reduction by induction. In the contracted graph a triangle traverses
at most one edge because there are two colors. Any cycle in that
graph lifts to a closed walk before contraction, joining successive
edge witnesses inside the components. The reduction would reduce
the cycle by backtracks alone, which is impossible.

On a finite tree carrying a probability measure, call a vertex a
strict median if every branch at it has mass less than $1/2$.
If no subset has mass $1/2$, there is a unique such vertex. Direct
each edge toward the heavier of the two sides. At most one edge
points away from any given vertex, so there is exactly one sink.

We use a compatibility property of medians. Let $R\subset T\times T'$
be a relation between finite trees, surjecting onto both, with
connected fibers in both directions. Suppose $R$ is connected by
steps moving at most one edge in each tree, allowing both to move
at once. If a probability distribution supported on $R$ has
marginals with strict medians $x,y$, then
$$
                            (x,y)\in R.                         \tag{1}
$$
Indeed, if the pair is missing, the fiber at $x$ lies in a single
branch $B$ at $y$ and the fiber at $y$ lies in a single branch $A$
at $x$. Then
$$
                 R\subseteq(A\times T')\cup(T\times B).
$$
Any point of $R$ outside this union has neither coordinate equal
to its median, so each coordinate is at distance at least two from
the corresponding branch. No allowed step could enter the union,
contrary to connectedness. But the two branches each have mass
less than $1/2$, proving (1).

## The slice construction

Write $b=m-r$, so the unmarked ground $U$ has $2b+1$ elements.
For a small vertex $X\subset M\cup\{\ast\}$ the corresponding slice
consists of sets
$$
               (X\cap M)\cup B,\qquad B\subset U,\qquad
               |B|=b+\mathbf1_{\ast\in X}.
$$
With only unmarked exchanges allowed, this is a Johnson graph.
Take its component tree $T_X$ for the given coloring.

Choose a cyclic order on $U$. Give each cyclic interval of length
$b$ mass $1/(2b+1)$, and do the same for length $b+1$. For $b=0$
these are just point masses. These measures are complementary,
and each pushes to a measure on $T_X$ with a strict median since
the denominator is odd. Color $X$ by the color of its median
component $C_X$. The components for $X$ and $X^c$ are complements
of one another, giving opposite colors.

We verify that $C_X$ and $C_Y$ have at least one actual Johnson edge
between them whenever $X,Y$ are adjacent in the small graph. Form
the relation between $T_X$ and $T_Y$ by all such edges between
components, using the whole slices.

* For a swap of two markers the two unmarked sets are identical.
  The relation is the joint image of this single Johnson graph
  under the two component maps. Thus it is connected with connected
  fibers, since each component in either graph is connected. Use
  the identical interval in both coordinates for the coupling in
  (1).
* For an exchange involving $\ast$, the relation before taking
  components is inclusion of a $b$-set in a $(b+1)$-set. It covers
  both layers. The incidence graph is connected, since consecutive
  $b$-sets in a Johnson walk lie in their common union. At any
  fixed set its neighbors in the other layer form a clique there.
  Moreover adjacent sets in either layer have a common neighbor
  in the other, by union or intersection. Hence the neighbors of a
  connected component form a connected set, proving the fiber
  condition. The same facts give connectedness of the relation by
  walking along incident pairs sharing one member. Couple the two
  cyclic intervals by using the same initial position. This is
  supported on inclusion and has the required marginals.

In both cases (1) gives the desired edge. Lift any walk using one
such witness per step and connect consecutive witnesses within the
median components. If the small walk ends at its complement, finish
in the last component at the complement of the actual starting set.
This proves the reduction.

## Seventeen arbitrary weights in every rank

On $KG(2k+2,k)$ take demand $d+e(S)$ with $1\le d\le k$,
where $e_i$ are nonnegative integers with sum $W$. Then the
price is **$W+2d+2$** if the weights are supported on at most
$$
                              12d+5
$$
points. This gives **17** points already for $d=1$. The sizes
of the individual weights have no bound.

Indeed take $m=k+1$. For $m<9$ the
[matching theorem](monochromatic-steps.md#theorem) gives the
claim. For $m\ge9$ put $r=\min(m,6d+3)$. If $r=m$ just use
the original layer. Otherwise take all the marked points in
$M$, padding to $2r-1=12d+5$. In either case use the
[middle-layer bound](Three-Exchanges.md#a-bound-in-every-larger-dimension)
at $r$. For a possible saving use the coloring and edge bounds
from [the charge for repetitions](Johnson-Trees.md#which-repetitions-cost-anything).
The smaller graph has a path to a complement making one use of
each coordinate and strictly fewer than $2d+1$ changes. Indeed
each three-step block has mean cost strictly below one, as does
each nonempty shorter block, and there are at most $2d+1$
blocks. Lift this path. The weights therefore contribute exactly
$W$ to the Hamming length bound, and the changes contribute
less than $2d+1$. This is impossible for complementary palettes
with $W+2d+1$ names. The ordinary Kneser construction with
added stars gives the upper bound.

More generally use any $9\le r\le m$ with the mean in
[that bound](Three-Exchanges.md#a-bound-in-every-larger-dimension)
strictly below $2d+1$ to protect $2r-1$ points. This gives
$(216/17)d+O(1)$ points as $d$ grows when the ambient rank permits.
For large $d$ the [square-root estimate](Reversal-Collisions.md)
protects order $d^2$ points with an absolute constant.
