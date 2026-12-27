# Four-sets with disjoint partners

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use [five marks and $W+3$ names](five-blocks.md#theorem), with
arbitrary nonnegative integer weights. Take a nonempty family
$\mathcal X$ of active ordinary four-sets such that **each has a
disjoint partner in the family**. Let $\mathcal T$ consist of
all triples in these four-sets. Then $\mathcal T$ has a coloring
with three colors such that

* disjoint triples have different colors,
* for every active pair $F$, at most two colors occur on triples
  avoiding $F$.

The second condition can use pairs outside the family. The colors
need not be names used anywhere in the palettes.

In particular there are no four mutually disjoint ordinary pairs
$G,F,U_0,U_1$ such that **all four** of
$$
                G\cup U_0,\quad G\cup U_1,\quad
                F\cup U_0,\quad F\cup U_1                    \tag{1}
$$
are active.

## Passing to a three-color problem

The disjointness graph on $\mathcal T$ is connected. All four
triples of a four-set are together in one component via any
triple of a disjoint partner. Two four-sets meeting in at most
two points have disjoint triples. Finally every four-set meets
at least one of two disjoint four-sets in at most two points.
If the graph is bipartite, two colors already suffice.

Otherwise take an odd closed walk $B_t$ visiting every triple,
adding trips out and back to an odd cycle as necessary. For
each $t$ take $\mathcal D_t$ to be all triples of $\mathcal T$
disjoint from $B_t$. This collection contains all the triples
of at least one four-set of $\mathcal X$.

We recall the [list intersection argument](fourset-graph.md#the-lists-have-a-common-base)
and specify the one extra check it needs here. In a marked-pair
column $I$, write $d=w_i+w_j+1$ for its demand and $M$ for its
entry. Call a collection varying if its entries have union of
size $d+1$. They all lie in the complement $K_I(F)$ of the
palette on $F+(T\setminus I)$ for each pair $F\subset B_t$.
These lists have size $d+1$. Hence for a varying collection
every triple meeting $B_t$ in at most one point has its entry
in the same list.

If there are at least two different varying lists, they have a
common $d$-subset $P_I$ except possibly for three lists
$$
          P+\{a,b\},\quad P+\{a,c\},\quad P+\{b,c\},
                     \qquad |P|=d-1 .
$$
Indeed successive collections in steps of two share an entry and
the walk has odd length, giving the intersection in the two-list
case. For distinct varying lists their roots $B_t$ meet in at most
one point. Thus each root has its entry in every other list.
This gives the assertion for three or more lists as in the
linked argument. Every entry lies in one of the varying lists
if there are any, by the same propagation in steps of two.

In the exceptional case label each triple by the first of $a,b,c$
in its entry, in a fixed order. All triples of a label meet a
root missing that label in at least two points, so they intersect.
At any active pair $F$ the entries off $F$ are $d$-subsets of
$K_I(F)$ of size $d+1$. They can skip at most one available name
before their first label. Thus we have the required coloring.

## Two constant four-sets

Suppose the exceptional case never occurs. In any column with
multiple lists record zero at $P_I$ and otherwise record the
unique extra name of the entry. Disjoint triples cannot have the
same nonzero record, by comparison with a varying list missing
that name. Each collection uses at most one nonzero record.
Some two successive triples of the walk have record zero by
[the two-zero argument](fourset-graph.md#excluding-two-different-constant-records).
For clarity, with two nonzero records $x,y$, avoiding $(0,0)$
would keep two positions in the states $(x,0),(x,y),(0,y)$
or in their reverses. A step of one position to another neighbor
of the stationary triple cannot switch groups. With three or
more varying lists, a change must have stationary record zero
since a varying root's entry lies in every other list. In both
cases an odd walk, which would exchange the positions, is
impossible without two zeros.

There cannot be two four-sets $H_x,H_y\in\mathcal X$ constant
in distinct nonzero records. Indeed let $D,E$ be disjoint
triples of record zero as just obtained. Take a four-set $X$
in the family avoiding $D$. Every pair in $X$ has list containing
$P_I$, and hence cannot miss triples of both records $x,y$.
It must lie in $H_x$ or $H_y$. This implies $X=H_x$ or $H_y$,
since a point outside each would give an uncovered pair, also
when a single point is outside both. Say $X=H_x$.

Now the collection at $D$ contains $E$ as well as the triples
of $H_x$. Its list is $P_I+\{x\}$. Every triple in $H_y$
must therefore meet $D$ in at least two points. This forces
$D\subset H_y$, contradicting its zero record.

## Completing the selection

For column $J$ let $A_J$ be the union of the intersections of
its two entries at successive triples on the walk. In each
multiple-list column $P_I\subseteq A_I$ by the two zeros.
If $I,J$ are disjoint marked pairs then $P_I$ avoids $A_J$.
Indeed a name common at a step in $J$ would be omitted in
column $I$ on both collections at that step. Each would then
be constant in one nonzero record, different across the two
collections since each contains the other's root. This gives
the two forbidden constant four-sets.

All remaining columns have union of size at most $d_I+1$.
The [selection for these columns](turn-palettes.md#choosing-the-remaining-columns)
now gives palettes $P_I$ of sizes $d_I$, disjoint on disjoint
marked pairs. The argument only needs $P_I\subseteq A_I$ and
$P_I\cap A_J=\varnothing$ for the already selected columns
and disjoint $I,J$. Each chosen name occurs somewhere in its
column. When the entries at $B_{t-1},B_{t+1}$ both differ
from $P_I$, they use the same extra name, by the collection at
$B_t$ in a multiple-list column and by the single spare elsewhere.
Thus [propagation on the odd walk](turn-palettes.md#five-marks-and-arbitrary-weights)
fixes nine columns and contradicts the site with a single mark
on a four-set opposite a walk triple. This proves the theorem.

## Four unions of pairs

Apply the coloring to (1). Record at each of the four-sets the
set of colors on its triples. Opposite corners have disjoint
color sets, and the union on any two adjacent corners has size
at most two since some active pair misses both. Also two corners
constant in color must have different colors since their
intersection has size at most two.

If every corner is constant, this requires four colors. Otherwise
one corner uses two colors $a,b$ and the opposite one is constant
in the third color $c$. The two adjacent corners use only $a,b$
by comparison with the first, and each is constant by comparison
with the opposite. So one is constant in $a$, the other in $b$.
Every pair in the first corner misses a triple of color $c$.
It must therefore lie entirely in one of these adjacent corners,
as in the two-constant-four-sets argument. But the first corner
is the union of two pairs, one in each adjacent corner. Taking
one point of each is impossible.

## When both orientations contribute

In the [directed coefficient](pair-parity.md#the-directed-coefficient),
suppose $A(G,F)=A(F,G)=1$. There are distinct points $z,u_0,u_1$
outside $G\cup F$ such that
$$
           X_i=G+z+u_i,\qquad Y_i=F+z+u_i
                           \qquad (i=0,1)                     \tag{2}
$$
are active with bits $c(X_i)=c(Y_i)=i$. These are the only
active four-sets containing one pair and avoiding the other.
The triples $G+z,F+z$ are deficient, and $G+u_i,F+u_i$ are full.
Moreover $\mathcal E$ contains all four faces
$$
           (X_i,F+u_{1-i}),\qquad (Y_i,G+u_{1-i}).
$$

Indeed from $A(G,F)=1$ take full triples $D\supset G,B\supset F$
with $n(D,B)=n(B,D)=1$ and $h(D)=1$. There is a four-set $X_1$
of bit one containing $D$ disjoint from $B$, and $Y_0$ of bit
zero containing $B$ disjoint from $D$. Reversal of the argument
using $A(F,G)=1$ supplies $X_0,Y_1$. Now $X_i$ meets $Y_i$ in
at least two points, so
$$
                X_i\setminus G=Y_i\setminus F=U_i.
$$
This also proves uniqueness of each $X_i$ by comparison with
$Y_i$ and conversely. The pairs $U_0,U_1$ differ since
$|X_1\cap Y_0|\le1$, and cannot be disjoint by (1). This gives
(2). The two full triples witnessing each direction must avoid
$z$ and so give the indicated members of $\mathcal E$.

Finally if $G+z$ were full, its coefficient $n(G+z,F+u_0)$
would be one since only $X_1$ can be used. The reverse
coefficient would need a four-set containing $F+u_0$ and
avoiding $G+z$, impossible by uniqueness. Similarly $F+z$
is deficient.
