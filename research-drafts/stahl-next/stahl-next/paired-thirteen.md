# Five pairs and three free points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On thirteen points choose **five disjoint pairs**. Retain only
the five-sets taking at most one endpoint from each pair. Give
the three remaining points arbitrary nonnegative integral weights
of sum $W$. With disjoint palettes on disjoint sites, demand
$1+e(S)$ costs exactly **$W+5$** on this ground.

In particular, for a split into eight ordinary points and five
more, with weights on at most **three** of the five, keep only
the sites meeting both parts. The price is still $W+5$. Pair
the eight internally and pair two of the five with weight zero.
Every retained site meets both parts.

The upper bound uses the ordinary Kneser coloring and the
prescribed stars. For the lower bound suppose $W+4$ names
suffice. The 32 transversals of the pairs form the vertices of a
five-cube. There are two steps. A winding argument forces three
colors on a square, then a finite certificate rules out that
square using just **two** of the three marked columns.

## Two spare names

Let $U$ consist of the ten endpoints and $J$ of the three free
points. Below, endpoint sets choose at most one from each pair.
At every full transversal $x$ choose a name $f(x)$. Opposite
vertices have different names. Let $P(D)$ consist of the names
on vertices disjoint from $D$. For $|D|=2$ we have $|P(D)|\le3$
by the demand at $D\cup J$. Equivalently each three-dimensional
face of the cube sees at most three names.

Write $V_i(A)$ for the palette on $A+i$ for a four-set $A$,
and $K_i(B)$ for the complement in the full palette of the names
on $B\cup(J-i)$ for a triple $B$. Thus
$$
\begin{gathered}
 |V_i(A)|\ge1+w_i,\qquad |K_i(B)|\le3+w_i,\\
 V_i(A)\cap P(A)=\varnothing,\qquad P(B)\subseteq K_i(B),\\
 A\cap B=\varnothing\ \Longrightarrow\
 V_i(A)\subseteq K_i(B),\quad |K_i(B)\setminus V_i(A)|\le2,\\
 A\cap A'=\varnothing,\ i\ne j\ \Longrightarrow\
                  V_i(A)\cap V_j(A')=\varnothing .
\end{gathered}                                                     \tag{1}
$$
These rules follow just by disjointness. They still hold on
intersecting every list with the names actually used by $f$,
apart from the lower bound on $|V_i(A)|$.

Fix two names $a,b$. In the bipartite graph of four-sets and
triples whose $P$ contains both names, join disjoint sets of
opposite ranks. On each edge, in the full palette,
$$
                V_i(A)=K_i(B)\setminus\{a,b\}.
$$
Consequently the vector of three palettes $V_i(A)$ is constant
on the four-sets of a component. No two of these four-sets can
be disjoint. Otherwise the three entries would be pairwise
disjoint, requiring $W+3$ names apart from $a,b$. This is the
[component argument at thirteen](three-thirteen.md#equality-from-two-names).

## A square with three names

We give the cubical version of the
[chain of swaps](three-thirteen.md#a-chain-of-swaps-in-all-ranks).
On a cube of any dimension at least two with antipodes differently
colored, suppose every square has at most two colors. Then there
is a chain of edges from an edge to its antipode, consecutive
edges in one square, **all exchanging the same two colors**
between a vertex and its antipode.

Indeed every closed edge walk reduces by backtracks and square
moves. Commute consecutive flips of distinct coordinates until
equal flips cancel. Thus the colors lift to a tree as in the
[reduced-word construction](winding.md#the-lift), since any
square walk on two colors reduces to a point. A whole square
lifts to one vertex or one closed tree edge. Draw the finite
tree with straight edges in the plane without crossings.

At $x$ take the vector from the lift of $-x$ to the lift of $x$.
Interpolate both positions linearly along edges. Call an edge
singular if the vector passes through zero, which requires an
exchange on the same tree edge. On any square containing a
singular edge both tokens therefore stay on that same tree edge,
occupying opposite ends at each vertex. All their nonconstant
steps on the square are exchanges.

Connect singular edges in common squares. If no component
is fixed by the antipodal map, give opposite components opposite
signs. On a nonsingular step take the actual change of argument
of the vector. On a singular step take $\pi$ times the component
sign, negating this if the color of $x$ decreases in a fixed
order. These increments reverse with the step, are unchanged
by taking its antipode, and are correct modulo $2\pi$.

The sum around each square is zero. At a singular square the
increases and decreases cancel. Otherwise each token moves on a
point or a closed tree edge. With distinct edges their product
has at most one corner forbidden by collision, so the loop
contracts there. On the same edge strict order is maintained,
which is a convex condition. Stationary tokens also give zero.
Now take a walk to the antipode and follow it by its antipodal
walk. Each half gives the same odd multiple of $\pi$, contrary
to reduction of the closed walk. A fixed component proves the
claim.

Apply this to $f$ if there is no square with three names.
For an exchange edge its four common choices $A$ have both
exchange names in $P(A)$, by the opposite edge. For consecutive
edges the three choices fixed on the square, reversed to their
opposite endpoints, give a triple $B$ disjoint from both
four-sets. Both names are in $P(B)$ by the square itself.
Thus the chain connects disjoint four-sets in one component,
a contradiction.

## Checking the rainbow square

First $f$ uses at most eight names. A name occurring at $g$
vertices has $1\le g\le16$ and occurs on at least
$$
                  10g^{2/5}\ \ge\ 10+\tfrac43(g-1)
$$
three-dimensional faces. Indeed the number of these faces is
the sum of the sizes of the ten two-coordinate projections.
Their product is at least $g^4$. To see this, choose a uniform
vertex of the color and expand the entropy of each coordinate
pair in increasing order. Conditioning each coordinate on all
earlier coordinates only lowers entropy. Each of the five
conditional entropies is counted four times, and the entropy of
a projection is at most the logarithm of its size. Apply the
arithmetic-geometric mean inequality and then the chord bound
from $1$ to $16$, using $16^{2/5}>3$. For $b$ names we obtain
$10b+4(32-b)/3\le40\cdot3$, as claimed.

It remains to use the following finite fact. A coloring of the
five-cube with antipodes different, at most three names in every
three-dimensional face and a square with three names cannot
satisfy (1) on the names of the coloring for even **two**
indices $i$, omitting the size bounds on the individual lists.
Only the bound on the difference is needed.

Run `leancap-run python3 -B paired_thirteen.py`. The
[checker](paired_thirteen.py) uses the
[unit propagation format](local-thirteen.md#certificate-specification)
with **11,555 inputs and 4,372 additions** ending in the empty
clause. Number the pairs $01,23,45,67,89$. A square with three
colors has a corner with its two neighbors all different. By
symmetry give $02468,03468,02568$ the colors $0,1,2$.
Order these three vertices first, then their antipodes in
the same order, then the remaining vertices lexicographically.
Number any further colors in order of first use.

The rows, with eight Boolean membership variables each, are the
32 vertices, the $P$ rows of sizes four, three, two, and the
$V_i,K_i$ rows in this order for each of two indices. Within
each list type use lexicographic order. Each vertex gets one
color and propagates it to the $P$ rows of four-sets disjoint
from it. Propagate $P$ down by inclusion and impose the size
bound three on the rows of pairs. The remaining clauses are
(1), including for each disjoint $A,B$ and each three names
the implication that if all three belong to $K_i(B)$ at least
one belongs to $V_i(A)$. Thus the check is independent of the
weights.
