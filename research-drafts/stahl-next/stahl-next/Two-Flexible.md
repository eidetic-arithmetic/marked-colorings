# Two possible singleton colors near a balanced member

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Use the proper four-coloring of five-sets on twelve points
obtained by giving intersecting misses color 4, as in
[the fourth-color test](Separated-Four.md#the-test).
Consider one connected component of rainbow four-sets under
reversible transitions. A component member is balanced if
each exterior part has size two.

**If the component has a balanced member and at least two
colors never occur as singletons in the component, there
are at least 90 misses.** There is no parity or six-set
assumption. The two colors that always have at least two
representatives can include color 4 or exclude it.

Call two such colors protected and denote them by $G$.
Call the other two colors flexible and denote them by $H$.
If the component is entirely balanced, use
[the balanced classification](Paired-Rainbows.md#the-sharp-ninety-for-a-balanced-component).
Otherwise there exists a balanced member with an unbalanced
neighbor. We analyze this situation.

## The protected colors at a balanced member

Fix a balanced member $A$. Index its neighbors $B_v$ by
$v\in\{0,1\}^4$, taking the transversal $T_v$ with one
point from each exterior pair according to $v$ and letting
$B_v$ be the other four points. For each $x\in A$ set
$$
                   f_x(v)=\text{color of }B_v+x.
$$
If $f_x(v)=i$ and $f_x(w)=j\ne i$, the choices must differ
in coordinate $i$ or $j$. Otherwise denote the two common
choices by $t_i,t_j$. Returning from $B_v$ with $x$ in place
of $t_i$ forces $A-x+t_i+t_j$ to have color $j$. The return
from $B_w$ using $x$ in place of $t_j$ forces color $i$.

For $i\in G$, at each $v$ exactly one $x\in A$ has
$f_x(v)=i$, and this $x$ is the same at the opposite
$\bar v$. Indeed one such point is required by protection,
and distinct points at opposite vertices would give disjoint
witnesses.

**If $f_x$ takes a protected value $i$, it is either constant
or takes just $i,j$ according to the parity of $v_i+v_j$.**
To see this, for each other value $j$ taken, all $v$ giving
$i$ must have a fixed parity $v_i+v_j$ modulo two. Otherwise
using their opposites as well would realize all four choices
in these two coordinates, excluding value $j$ everywhere.
The $j$ values must have the other parity. If there were two
other values $j,k$, choose a vector satisfying the required
parities for $i$ against every other value except $j$.
Only $j$ is possible there. Now choose instead a vector
satisfying the required parities except against $k$, keeping
the bits at $j,k$ fixed. This is possible by flipping $i$
and all bits outside $i,j,k$. Only $k$ is possible there,
contrary to the two-coordinate restriction for $j,k$.
The assertion follows.

In the nonconstant case, a second point must account for $i$
on the complementary half of the cube. By the same description
it uses the same partner $j$ and opposite parity rule. Together
they supply exactly one of each of $i,j$, and no further point
can have value $j$ by comparison with the opposite vertex.
This proof of the protected-color assertion works for any
number of colors and the same number of interior points,
with exterior pairs throughout the reference member.

Now assume $A$ has an unbalanced neighbor. A protected color
cannot be paired with a flexible one by this rule. That would
leave three colors occurring exactly once on $A$ at every
neighbor, forcing balance. Thus there is a fixed pair $E$
of interior points giving the two protected colors in
some order, determined by the two protected choices only.
The remaining pair $Y$ gives flexible colors determined by
the two flexible choices only, by the two-coordinate
restriction. Partition the ground as
$$
          S=E\cup\bigcup_{i\in G}P_i(A),\qquad
          W=Y\cup\bigcup_{i\in H}P_i(A).
$$
Thus $|S|=|W|=6$. We have a product of choices at these
neighbors without assuming a split of supports throughout
the component.

## The six points on the flexible side

Write $Y=\{4,5\}$ in local point notation for $W$, with
the two exterior pairs $01,23$ in colors called 0 and 1.
The four pairs $Z$ taking one of each are $02,03,12,13$,
in that order. At the neighbors with $W$ part $Z$, the
labels of $4,5$ are binary words $f,g$ indexed by these
four choices. The other exterior points of $W$ keep their
original labels. Disjointness gives $g(Z)=1-f(\bar Z)$
where $\bar Z$ uses the other member of each pair. Hence
$Z$ gives an unbalanced neighbor precisely when $f$ differs
at opposite choices. Up to permuting within pairs,
interchanging the two flexible colors with their exterior
pairs, and interchanging $4,5$, the possibilities are
$$
                 (f,g)=(0001,0111),\qquad (0011,0011).
$$
Indeed a word of weight one or three gives the first form.
At weight two the ones must be adjacent to give imbalance,
yielding the second form.

Let $\mathcal U$ consist of $Y$, the four pairs $Z$, and all
$W\setminus(Z\cup\{u,v\})$ for $u,v$ of different exterior
colors at $Z$. In the two cases respectively its omitted
pairs are
$$
               01,23,04,35 \qquad\text{or}\qquad 01,23,04,05 .
$$
This is obtained directly by trying the six pairs at each $Z$.
Consequently $|\mathcal U|=11$ and every triple of $W$ contains
a member of $\mathcal U$.

## Propagating the protected pairs

We build a bipartite graph of pairs in $S$. Its two sides
are lists $L,R$ and the same pair may occur on both lists.
A left pair $D$ gives a balanced member $D\cup Y$ with
the original exterior labels on $W\setminus Y$, and two
of each protected color on $S\setminus D$. A right pair
$F$ gives all four members $F\cup Z$, with the flexible
labels just described, and two of each protected color
on $S\setminus F$ independent of $Z$. Edges are binary
transitions on $S$, using a transversal of the two
protected colors and keeping its labels. Start on the
left with $E$. The local splitting already proved gives
its four right neighbors.

From any right pair $F$ take any binary transition to $D$
in $S$. At every $F\cup Z$ use this transition together with
the two points of $W\setminus(Y\cup Z)$ as the flexible
representatives. This gives $D\cup Y$. Varying $Z$ forces
all four exterior labels on $W\setminus Y$. Protection
therefore gives two of each protected color on
$S\setminus D$. In particular $D\cup Y$ is balanced.

This left member has an unbalanced neighbor $F\cup Z$.
The protected-color assertion applies again, and identifies
the protected interior pair as $D$ by looking at this
neighbor. Thus **every** binary transition from $D$ gives
a right pair, since the protected labels are independent of
$Z$ and the flexible labels for each $Z$ agree with those
already known at $F\cup Z$. This continues the construction.
All labels are well defined by the actual sites used, and
reversal gives a connected four-regular bipartite graph.
In particular $|L|=|R|=m$.

For every pair $Y'$ in $\mathcal U$ obtained by returning
from a $Z$ with two different labels, all $D\cup Y'$ for
$D\in L$ are present with **all their prescribed protected
extensions**. Indeed use any right neighbor $F$ of $D$
with this $Z$, making the indicated return on $W$.
Every protected exterior point at $D$ occurs in a transversal
to some such $F$ and keeps its color on reversal.
The same conclusion for $Y$ is given initially. For the
four pairs $Z$ themselves we have the analogous statement
with the right list.

## Sizes and shadows on the protected side

At each left pair $D$, the assignments to its two points
at its four neighbors are either fixed or transposed with
parity, by the protected-color assertion.

In the parity case, the left list already has at least
13 pairs. It includes $D$, all eight pairs with one point
in $D$ and one outside, and the four transversals of the
exterior pairs at $D$. For a single exchange to a prescribed
exterior point, vary the other representative to choose
either interior point by parity. For a double exchange
return with both points of $D$ as representatives.

If all assignments at left pairs are fixed, both lists are
the nine pairs taking one point of each of two fixed triples.
Indeed at $D$ put its two interior points into the two exterior
pairs according to their fixed colors. In one exchange
$D'=D-a+t_i$ the point $a$ gets its old color $i$ and the
other interior point keeps its color, by the common right
neighbor. The two exterior points of the other color stay
fixed by varying that representative. The remaining exterior
point must have color $i$ by the counts. Thus the partition
persists. Single exchanges connect the left list, since
on two steps through a right pair one can change the two
representatives one at a time. All exchanges within the two
triples are available. This gives the full left list, and the
right list follows by taking its neighbors.

On **either** list the number of distinct triples arising
as extensions in any one protected color is at least nine.
For $m\ge13$ count $2m$ occurrences, with at most three per
triple. For the product case a triple contains at most two
listed pairs, giving at least $18/2=9$.

## Counting misses

If color 4 is protected, every one of the eleven pairs of
$\mathcal U$ supplies at least nine misses using three points
of $S$, by the appropriate list. This gives **99**.

Suppose instead color 4 is flexible. For each right pair,
the triples containing a $Z$ consist of four triples on
$W\setminus Y$ and eight
triples with one point of $Y$. These give two of each
color on $W\setminus Y$, and four of each among the other
eight by the relation between $f,g$. Thus each right pair
gives six misses, and each left pair gives two further
misses from triples containing $Y$. If $m\ge13$, this
gives at least **104**.

In the remaining case both lists are the same product.
For any listed pair $F$ and any triple $D$ of $W$, the
site $F\cup D$ must use a flexible color. Choose
$Y'\in\mathcal U$ inside $W\setminus D$ and take a left
neighbor $E'$ of $F$ on the protected side. The two protected
representatives on the edge $E',F$ extend $E'\cup Y'$ in
the two protected colors, and both witnesses avoid
$F\cup D$. This uses equality of the two lists and of their
labels in the product case.

There are now $9\cdot20$ sites of this form. Pair each
triple of $W$ with its complement, and between the two
copies of the nine protected pairs match them disjointly
by cycling each three-point block one step. Each disjoint
pair must use both flexible colors. Thus 90 sites have
color 4, completing the proof.
