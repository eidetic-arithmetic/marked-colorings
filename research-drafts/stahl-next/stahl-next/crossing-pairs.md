# An even crossing number from four-set witnesses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use [five weighted points](five-blocks.md#theorem) with $W+3$
names on an active family closed under subsets. Suppose the
[graph of active four-sets](fourset-graph.md#theorem) with
intersection at most one as adjacency is bipartite.

Take a graph $J$ whose vertices are ordinary pairs. Require
each edge $GF$ to have **witnesses** $X,Y$, active four-sets
with
$$
      G\subset X,\quad F\subset Y,\quad G\cap Y=F\cap X=\varnothing,
                     \qquad |X\cap Y|\le 1.                    \tag{1}
$$
In particular $G,F$ are disjoint. For each fixed $G$ require
its neighbors $F$ to form a graph of even degrees on the ordinary
points.

**In every linear order of the ordinary points, an even number
of edges of $J$ interlace.** Here an edge interlaces if the four
points alternate between its two pairs. No matching or connectivity
assumption on the graph formed by the ordinary pairs is needed.

In the [interlacing test](pair-parity.md#result) take $J$ to
consist of the pairs with $q(G,F)=1$ as edges. They satisfy (1).
Indeed either $A(G,F)$ or $A(F,G)$ must be one. If both vanish
then $p=0$ at this pair and every formula for the correction
gives zero. Thus there are full triples $D\supset G,B\supset F$
with $n(D,B)=n(B,D)=1$. Take $(X,B),(Y,D)$ in the collection
with $X\supset D,Y\supset B$.

Consequently **only a failure of even degrees can obstruct these
fillings**, even when the directed coefficient is asymmetric.
This includes the [symmetric case](symmetric-pairs.md#theorem)
and leaves the [specific empty-list pattern](pair-parity.md#when-a-degree-can-be-odd).

## A three-color test at two points

We can work in one connected component of $J$ with edges,
since the degree condition at each vertex is internal to its
component. Give the **vertices** of $J$ any proper coloring with
at most three colors. For ordinary points $v,w$ form the matrix
over $\mathbb F_2$
$$
        d_{ij}(v,w)=\sum_{\substack{G\ni v,\ F\ni w\\
                     G\ {\rm color}\ i,\ F\ {\rm color}\ j}} [GF\in J].
$$
The diagonal is zero. Every row and column has sum zero by even
degrees. Thus **all six off-diagonal entries are equal**.

If any edge interlaces, among the four comparisons of one point
of $G$ against one point of $F$ an odd number have the first
point earlier. The converse is immediate from the six orders
of the two pairs. Thus the total interlacing parity is
$$
                   \sum_{i<j}\sum_{v<w} d_{ij}(v,w).           \tag{2}
$$
If odd, some $v,w$ have all six off-diagonal entries one. In
particular each of $v,w$ belongs to vertices of all three colors.
This already rules out bipartite components.

## A three-coloring of the witness triples

Suppose the component is nonbipartite. Choose one pair of
witnesses for each edge and collect these four-sets in
$\mathcal X$. Let $\mathcal T$ consist of all their triples.
We will obtain a coloring of **these triples** by three colors,
proper on disjoint triples, with at most two colors on the
triples avoiding any active pair.

At every edge choose triples $D\subset X,B\subset Y$ containing
$G,F$ respectively, each avoiding the opposite four-set.
Call these chosen triples roots. Join the two roots. To connect
the roots at a fixed $G$, consider two of them $D,D'$ coming
from $X,Y$ and $X',Y'$ respectively, with opposite roots $B,B'$.
Join $D$ to $D'$ by two edges via a triple $T\subset Y$ avoiding
$D'$. This is possible since $Y$ avoids $G$, and $T$ also
avoids $D$. If $D'$ misses $Y$ use $T=B$. Equal roots need
no connection.

The resulting graph of triples is connected and nonbipartite.
Every edge is a disjoint pair of triples. A bipartition would
assign the same part to all roots at each $G$ and opposite parts
to the ends of each edge of $J$. Take an odd closed walk
visiting all vertices of this graph. Every edge touches a root,
and every four-set in $\mathcal X$ avoids some root.

As in the [three-color reduction](paired-foursets.md#passing-to-a-three-color-problem)
use as the collection at each walk triple all triples of
$\mathcal T$ disjoint from it. The collections cover $\mathcal T$.
The exceptional three lists in a column give the desired coloring.
Otherwise use the common bases $P_I$ and the records in the
multiple-list columns. There cannot be two four-sets constant
in distinct nonzero records, by the
[two-zero argument](paired-foursets.md#two-constant-four-sets).
Indeed at least one of two consecutive zero records is at a root
with an opposite four-set.

To [complete the selection](paired-foursets.md#completing-the-selection)
it remains to exclude two collections at a step constant in
distinct nonzero records $x,y$. This is immediate when each
endpoint has an opposite four-set in $\mathcal X$. Otherwise
the step comes from one of the two-edge connections above and
$T$ has no opposite four-set in $\mathcal X$. So $D'$ meets
$Y$ in exactly one point and $T$ is the unique triple in $Y$
avoiding $D'$.

Suppose the collection at $D$ is constant in $x$ and that at
$T$ in $y$. Then $Y$ is constant in $x$, and $D'$ has record
$y$. If $X'$ is constant in $y$ we are done. Otherwise the
collection at $B'$ varies with list $P_I+\{y\}$. Every triple
of $Y$ must meet $B'$ in at least two points by the list rule,
so $B'\subset Y$. Since $B'$ avoids $D'$ this gives $B'=T$,
impossible since $B'$ has an opposite four-set.

For the other step, suppose the collection at $D'$ is constant
in $x$ and that at $T$ in $y$. Now $Y'$ is constant in $x$
and $D$ has record $y$. Variation on $X$ similarly forces
$B\subset Y'$. Thus $B\subset Y$ avoids $D'$, again giving
$B=T$. This excludes both steps.

In particular a name in $P_I$ cannot occur on both ends of a
walk edge in a disjoint column, since the two collections
would then have the two forbidden constant records.
[Selection and propagation](paired-foursets.md#completing-the-selection)
give the contradiction at a root with an opposite four-set.
This proves the three-color assertion.

## Colors on four-sets

Write $S(X)$ for the colors on the triples in $X\in\mathcal X$.
Each $S(X)$ has one or two colors, since $X$ has an opposite
triple. In (1) the sets $S(X),S(Y)$ are incomparable, using
the two opposite roots. Call a four-set constant if it has
one color and mixed if it has two.

If constant four-sets of colors $a,b$ both exist, there is no
mixed four-set with colors $a,b$. Indeed its opposite triple
has the third color, so each pair in the mixed four-set must
lie in one of those constant four-sets. Otherwise it misses a
triple of each color. This would put the entire mixed four-set
in a constant one, as in the
[argument with two constant four-sets](paired-foursets.md#two-constant-four-sets).

We now construct a proper coloring of $J$ itself and use (2).

## At most one color on constant four-sets

At $G$ choose a color absent from the triples of $\mathcal T$
avoiding $G$. In particular a mixed opposite witness $Y$ forces
the unique color outside $S(Y)$. This coloring is proper.
For two mixed witnesses use incomparability. If one witness
is constant in $a$, the other must be mixed in the other two
colors. The vertex on the constant side has color $a$ and
the other vertex cannot have color $a$.

Suppose all six entries at $v,w$ in (2) are one. Then $v$
lies in every constant four-set, since a pair through $v$
assigned its color must meet every triple there. Thus **every**
opposite witness for a pair through $v$ is mixed.

For each color $i$ take one pair of that color containing $v$
and one incident edge. Write its chosen root $D_i$ as $v+H_i$.
The three pairs $H_i$ are mutually disjoint. Indeed every pair
of $D_i$ avoids the opposite mixed four-set, so sees the two
colors other than $i$ on triples avoiding that pair. A pair
in $D_i$ and $D_j$ for $i\ne j$ would therefore see all three.

Now for **any** pair of color $i$ through $v$, every opposite
witness $Y$ must be the union of $H_j,H_k$ for the other two
colors. In fact $Y$ uses $j,k$. Every pair of $D_j$ must meet
$Y$ since it already sees the colors other than $j$ off that
pair. Thus $Y$ contains at least two points of $D_j$ and
avoids $v$, proving $H_j\subset Y$, and likewise for $H_k$.
The nonzero entries in each row at $v,w$ force $w$ to be in
each of these three unions. Their intersection is empty.

## Two colors on constant four-sets

Say the constant colors are $a,b$ and the third is $c$.
Every witness is of type $a$ or $b$, meaning its color set is
$\{a\}$ or $\{a,c\}$ in the first case and likewise for $b$.
Indeed the mixed set $\{a,b\}$ is excluded above. Opposite
witnesses have opposite types by incomparability.

At $G$, take the type of its own witness $X$ if that type is
the same for every incident edge. If both types occur, assign
$c$. In that case the opposite witnesses include both types
and all avoid $G$. Their union of colors has size at most two,
so they are all constant, including at least one of each
constant color. Every triple in $\mathcal T$ containing $G$
must then have color $c$, since it meets each of these constant
four-sets in at most one point. Consequently every own witness
at $G$ is mixed. Each neighbor has a constant witness of its
own and cannot be assigned $c$. Thus the coloring is proper.

If the six entries at $v,w$ are one, use $d_{ca}(v,w)$.
The pair containing $w$ in a contributing edge must lie in
**every** constant four-set of color $a$, since it avoids a
mixed witness with colors $b,c$. By $d_{cb}$ it lies, possibly
via a different pair through $w$, in every constant four-set
of color $b$ as well. So $w$ cannot lie in a vertex colored
$c$, which requires opposite constant witnesses avoiding it.
This is a contradiction.

## Three colors on constant four-sets

Every witness is constant. There is just one four-set of each
color. Indeed let $X$ be of color $a$ and take an opposite
witness $Y$ of color $b$. Every pair in $X$ misses a triple
of $Y$, so must be contained in all four-sets of color $a$
or in all of color $c$. Covering the pairs by these two
intersections forces one intersection to contain $X$, giving
uniqueness.

On these three four-sets the graph of intersection at most
one is bipartite by hypothesis, with no isolated vertex.
It is a path. Assign each $G$ the part of any witness
containing it. This is well defined since two such witnesses
cannot be adjacent. It gives a bipartition of the component,
again a contradiction. This completes the proof.
