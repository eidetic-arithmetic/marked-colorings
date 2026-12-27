# One balanced crossing suffices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Only the two incident components

Assume the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Take **one** crossing $C=A+x,D=B+x$ with the usual three
representatives. Suppose $i$ is a common choice of color for
the partial replacement lists of $C$'s and $D$'s swap components.
A component without such lists permits any choice.
For the other two colors $j,k$ suppose the crossing is
[balanced](Balanced-Crossings.md#two-fixed-blocks):
the numbers of extensions of those colors at $B$ by points
of $C$ equal the corresponding numbers at $A$ by points of $D$.

**There are at least 90 misses.** In contrast to the hypothesis
on a [whole connected component](Balanced-Crossings.md#an-odd-walk-suffices-without-closure-of-all-swaps),
the colors of partial lists beyond the two incident swap
components are unrestricted. There is still no hypothesis
on inactive misses or six-set coverage away from active misses.

We prove a result needing just the layer data at the two
ends. In particular when the two exterior partitions have
the same two singleton classes, of the same respective colors,
and the crossing uses those two representatives, **the conclusion
holds with no hypothesis on the partial lists**.

## Anchors and their neighborhoods

Partition the points into $S,S_j,S_k$ of sizes
$2m,2b_j+1,2b_k+1$, with $m+b_j+b_k=5$, $m\ge1$.
Call an $m$-set $X$ in $S$ an anchor if all sites
$$
                X\cup Y_j\cup Y_k,\qquad
       Y_l\in\binom{S_l}{b_l}\quad(l=j,k)
$$
are active misses, with each exterior point of color given by
its block, using color $i$ on $S$. Suppose the two anchors
$X,Y$ intersect in the single point $x$. Write $t$ for the
unique point of $S$ off their union.

These hypotheses follow for the stated crossing by the
[two fixed blocks argument](Balanced-Crossings.md#two-fixed-blocks).
Indeed constructing all distributions at this single crossing
uses only swaps in the two incident components. The supports
of colors $j,k$ there are $S_j,S_k$, and their full factors
give the required anchors $C\cap S,D\cap S$. With two common
singleton classes the anchors are immediate, taking $m=5$.

Fold the $m$-sets of $S$ into complementary pairs and join
pairs when some orientations differ by one exchange.
**Every vertex in the closed neighborhood of any anchor costs
at least**
$$
                d=\binom{2b_j+1}{b_j}\binom{2b_k+1}{b_k}
$$
**misses**, using sites with the indicated layer sizes in the
two other blocks. At the anchor this is immediate. For a
neighbor $F=X-z+w$, pair the choices of the other two layers
with disjoint choices there. A bijection exists by regularity
of the disjointness graph between two copies. For each layer
pair use as representatives $w$ and the single leftover point
in each of $S_j,S_k$. The
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
at $X$ with the first layers says at least one of $F$ with
those layers and $S-F$ with the paired layers is missed.
This proves the count, regardless of the exterior classes
at the new sites.

For $m\le3$ the whole folded graph is a closed neighborhood.
The vertex counts $1,3,10$ and corresponding minima
$100,30,9$ for $d$ give the bound.
We handle $m=4,5$ separately.

## Four points

Here $d=3$. The closed neighborhoods of $X,Y$ cover 26
vertices. Any third anchor at a different vertex raises the
coverage to at least 30, sufficient. The small counts are
checked below.

If there is no such third anchor, consider the six vertices
given by
$$
             X-z+t\quad(z\in X-x),\qquad
             Y-z+t\quad(z\in Y-x).
$$
They are distinct even after folding, since they all contain
$x,t$ and have different remaining points. They are different
from the original two vertices.

For each of them **both** orientations have all their layers
missed. Indeed pair the layers as above for $X-z+t$. With
the chosen layers at $X$ and the paired layers at $Y$ we
are at the original two swap components. In the three-way
rule an active outcome on the first side is a swap from the
chosen site with $X$. An active outcome on the other side
is a swap from the paired site with $Y$, exchanging $x$ for
$z$. Both are moves within $S$. The new site would retain
the same exterior blocks by
[adjacency](Partial-Lists.md#moving-a-representative), and
would occur with all the layer choices by the
[swap product](Full-Factor.md#the-product). Hence either
active outcome would give a third anchor. Without one, both
sites are missed. The proof for $Y-z+t$ is identical.
The count is now at least $(26+6)3=96$.

For the formulation starting with just two anchors, their
layers are connected by swaps, so the same argument applies.
The full layer factors persist through swaps inside $S$ by
commutation.

## Five points

Here $S_j,S_k$ are singletons with points $t_j,t_k$.
For each $w\in Y-x$ there is an anchor at the vertex
of $X-z+w$ for **some** $z\in X$.

Indeed if $X-x+w$ is active it is itself an anchor by
adjacency. If it is colored then the opposite orientation
of $X-x+w$ is active and adjacent to $Y$, again giving an
anchor. Otherwise $X-x+w$ and $B'+x$ are inactive, where
$B'=S\setminus(X\cup\{w\})$. Use a colored facet $X-z+w$
of $X+w$, guaranteed by the first active condition.
The opposite $B'+z$ is active. Its extension color at $x$
is $i$ by the
[rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
at $B'$, since $X-x+w$ is inactive. At $B'+z$ deleting $z$
and adding $x$ yields a miss. All other missed replacements
in $X-z$ therefore also have extension color $i$.
Colored ones have color $i$ by the three-way rule at $X$.
The representatives $w,t_j,t_k$ have their indicated colors,
proving that $B'+z$ is an anchor.

Symmetrically for each $w\in X-x$ some $Y-z+w$ has an anchor
at its vertex. The closed neighborhoods of the original
vertices and these eight new ones cover at least 90 vertices
regardless of the choices. Since $d=1$, this completes the
proof.

## Checking the neighborhoods

Represent each complementary pair by the member avoiding
$t$. The closed neighbors of such a representative are exactly
the sets meeting it in $m,m-1$ or one point. The
[short enumeration](balanced_neighbors.py) takes the first
$m$ points as $X$ and the remaining $m-1$ points together
with the first as $Y$. In rank four it tries each third
vertex. In rank five it varies the eight removed points
independently and takes a union of closed neighborhoods.

~~~sh
python3 -B balanced_neighbors.py
~~~

~~~text
rank four 26 30
rank five 390625 90 9
~~~

There are nine choices out of $5^8$ attaining the minimum
coverage in the rank-five calculation.
