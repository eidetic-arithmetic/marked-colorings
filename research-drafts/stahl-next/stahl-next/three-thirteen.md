# Three marked points at order thirteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For five-sets on thirteen points and arbitrary nonnegative integer
marks supported on at most three points, demand $1+e(S)$ costs
**$5+W$**. An ordinary coloring and the marked stars attain this.

Here is a proof independent of the [two-mark calculation](local-thirteen.md).
Designate three points carrying all weight, allowing zero weights.
Write $U$ for the other ten points. Suppose $4+W$ names suffice.
Choose one name $f(S)$ on every ordinary five-set. Complementary sets
have different names. Every eight points see at most three chosen
names, since the complementary five-set needs $1+W$ names.

## Equality from two names

For a four-set $A$ and a triple $B$ in $U$, write $L(A),T(B)$ for
the names chosen on five-sets inside $U\setminus A,U\setminus B$
respectively. For each designated point $i$, let $P_i(A)$ be the
palette on $A+i$, and $K_i(B)$ the complement in the full palette of
the names used on $B$ extended by the other two designated points.
Then
$$
 |P_i(A)|\ge e_i+1,\quad |K_i(B)|\le e_i+3,\quad
 P_i(A)\cap L(A)=\varnothing,\quad T(B)\subseteq K_i(B).
$$
For disjoint $A,B$ we also have $P_i(A)\subseteq K_i(B)$.

Fix two names $D=\{c,d\}$. Keep the four-sets with $D\subseteq L(A)$
and the triples with $D\subseteq T(B)$. Join opposite ranks when
disjoint. On any such edge,
$$P_i(A)=K_i(B)\setminus D.$$
In particular three common names on an edge are impossible.
The vectors of three palettes agree on all four-sets in a component.
**No component contains disjoint four-sets.** Otherwise extending
the two disjoint traces by different points shows that the three
common palettes are pairwise disjoint. They would need $W+3$ names
while avoiding $D$, leaving only $W+2$.

## A chain of swaps in all ranks

The following strengthens the [even winding lemma](winding.md#even-order).
Color the $k$-sets of $2k$ points, $k\ge2$, with complementary sets
different and no rainbow Johnson triangle. Call an exchange a swap
when the two colors on a set and its complement exchange places.
**There is a chain of swaps from an edge to its complementary edge,
consecutive edges lying in one Johnson triangle.** All swaps in this
chain use the same two colors.

Use the [tree lift and triangle reduction](winding.md#the-lift).
For a set $S$ take the difference of the planar positions of the
lifted $S,S^c$. Along a Johnson edge move both tokens linearly. Call
the edge singular if the difference passes through zero. This happens
only when the tokens traverse the same tree edge in opposite directions,
so a singular edge is a swap. In a triangle containing a singular edge,
both tokens at the third vertex must still be endpoints of that same
tree edge, since each token's three positions form a clique in a tree.
They occupy different ends. Hence exactly two edges are singular and
the third keeps the ordered pair fixed.

Connect singular edges lying in one triangle. Complementation permutes
the components. Suppose none is fixed. Give the components opposite
signs within each complementary pair. On a directed nonsingular edge
use the actual change of argument of the difference. On a directed
singular edge use $\pi$ times its component sign, negated if the first
token moves from the larger color to the smaller in some fixed order.
These increments reverse under edge reversal and are unchanged by
complementing the entire move. They are correct changes modulo $2\pi$.

The sum around each triangle is zero. At a singular triangle the two
assigned increments cancel. Otherwise the two tokens move on two
closed tree edges or points. For distinct edges their parameter
rectangle has at most a corner removed by collisions, so the loop
contracts there. For the same edge strict order persists, and a
stationary token likewise gives a contractible collision-free region.
The triangle reduction now gives zero around every closed walk.
A path to the complementary set has increment an odd multiple of
$\pi$. Following it by the complementary path doubles this increment,
a contradiction. A fixed component supplies the chain.

Apply this with $k=5$ to $f$ if no triangle is rainbow. Associate to
each swap the intersection $A$ of its two five-sets. Their complements
show that $L(A)$ contains the two swap colors. Consecutive swaps have
the same intersection or lie in a common six-set. In the latter case
take any triple $B$ outside that six-set. Its $T(B)$ contains both
colors and connects the two intersections. The initial and final
intersections are disjoint, contrary to [component equality](#equality-from-two-names).

## Three distinguished colors suffice in the rainbow case

If a six-set sees three colors, take them on the subsets of $012345$
omitting 3, 4, 5 respectively. Otherwise, by the swap argument, a
rainbow triangle extends one four-set. Take $0123$ extended by 4, 5,
6 respectively. In either case name the three colors $0,1,2$ and
replace every other chosen color by a single symbol $*$.

This compression only concerns the ordinary choices. Complementary
sets may both receive $*$. We use neither disjointness nor equality
of actual names for two occurrences of $*$. We do use cardinality
upper bounds, which survive compression. Every eight-set and every
Johnson ball sees at most three symbols. For a ball use its center
and three neighbors to witness a violation on at most eight points.
In the second case every six-set sees at most two symbols.

For each of the three actual colors $c$ retain two more predicates:
$$
 R(A,c):\ c\in\bigcap_i P_i(A),\qquad
 Z(B,c):\ c\in\bigcap_i K_i(B).
$$
Membership in $T(B)$ implies $Z(B,c)$. So does $R(A,c)$ if $A,B$
are disjoint. Two disjoint four-sets cannot both have $R$ for the
same color, by extending them by different designated points.
No color in $L(A)$ has $R(A,c)$.

The important propagation step is that if $A,B$ are disjoint,
$Z(B,c)$ holds for all three colors, and the two colors other than
$d$ belong to $L(A)$, then $R(A,d)$ holds. Indeed every $P_i(A)$
can miss at most two elements of $K_i(B)$ and must miss those two.

These implications, with the [component test](#equality-from-two-names)
for pairs of actual colors, are inconsistent in each branch. Run
`python3 -B three_thirteen.py` to check the finite proof. The top
branch has 9907 input clauses and 1612 additions. The star branch
has 15229 inputs and 2308 additions.

## How to check the calculation

[The checker](three_thirteen.py) reads the
[certificate format](local-thirteen.md#certificate-specification)
with four literals per row, positive index $4i+c+1$ for row $i$,
symbol $c$ (3 means $*$). In lexicographic order within each group
the rows are the 252 ordinary choices, $L$ indexed by four-sets,
$T$ indexed by triples, eight-set palettes indexed by omitted pairs,
and Johnson balls indexed by center. The $R,Z$ rows start at 1300
and 1600 respectively, indexed by four-sets and triples. They use
only the three actual colors. Membership in an ordinary choice implies
membership in each observing row, and $L(A)\subseteq T(B)$ for
$B\subseteq A$.

For a component clause the checker uses only the $L,T$ memberships
in that clause. It reconstructs the bipartite graph on these traces
and tests for disjoint four-sets in a single component. The search
found such clauses by testing candidate assignments and adding
violated paths. The proof needs no completeness assumption about
that search. As in the two-point calculation, the certificates are
trimmed unit-propagation proofs and replay uses no solver.
