# Exchanging two pairs with three possible extensions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [interlacing test](pair-parity.md#result). For any
subcollection with even incidence at the full faces of size
six, let $A(G,F)$ denote its
[directed coefficient](pair-parity.md#the-directed-coefficient).

**If $A$ is symmetric, the test sum is zero.** More generally
there is no path from $(G,F)$ to $(F,G)$ through the states
$$
                       A(G,F)=A(F,G)=1                         \tag{1}
$$
changing just one point of one pair at each step.

The assertion requires no restriction on empty pair lists.
In particular an obstruction to the simultaneous fillings
requires $p(G,F)=A(G,F)+A(F,G)=1$ somewhere. This coefficient
counts all full-full extensions with odd incidence in one
direction, independently of the four-set coloring.

## The three extra points

By [the four-union obstruction](paired-foursets.md#when-both-orientations-contribute)
each state in (1) has distinct points $z,u_0,u_1$ outside
$G\cup F$, with active four-sets
$$
           X_i=G+z+u_i,\qquad Y_i=F+z+u_i\qquad (i=0,1).
$$
These have four-set bit $i$. The proof below needs only these
four active sets at each step and the two-coloring of all active
four-sets, where equal bits imply intersection of size at least
two.

Consider a move from $(G,F)$ to $(G,F')$ replacing $f\in F$
by $x$. Write $U_i=\{z,u_i\}$ with primes for the new state.
Comparing $X_i$ with $Y'_i$ and $X'_i$ with $Y_i$ gives
$$
                U_i\subseteq F'\cup U'_i,\qquad
                U'_i\subseteq F\cup U_i .
$$
Thus $U_i$ stays the same unless $x\in U_i$, in which case
$x$ is replaced by $f$ there. In particular the three possible
extensions of $G$ by one of $z,u_0,u_1$ retain at least two
triples. The same rule applies when $F$ stays fixed.

## Three colors along a hypothetical exchange

Suppose the path exists. At each state take a graph with the
three indicated extensions of $G$ on one side and those of $F$
on the other, joining disjoint triples. It is a six-cycle,
since the two extra points used at an edge must be different.
Take the union along the path, identifying equal triples.
This graph is connected and nonbipartite. Indeed a bipartition
would give one part to the three triples on one side, the other
part to the other three. The part of the stationary side is
preserved at each step by the preceding observation. This
precludes exchange.

Let $\mathcal X$ consist of all the displayed four-sets on the
path, and $\mathcal T$ of **all** their triples. We claim a
three-coloring of $\mathcal T$ as in
[four-sets with disjoint partners](paired-foursets.md#theorem).
Here the four-sets might meet in one point, so we give the
additional argument.

Choose an odd closed walk $B_t$ visiting every vertex of the
union of the six-cycles, using just the edges in that union.
Use all triples in $\mathcal T$ avoiding $B_t$ as the collection
at $t$. These collections cover $\mathcal T$, since $F+u_{1-i}$
avoids $X_i$ and likewise on the other side. Hence the
[intersection argument](paired-foursets.md#passing-to-a-three-color-problem)
applies. The exceptional three lists already give the desired
coloring. Otherwise, in every column with multiple lists use
the common base $P_I$ and the records as there.

The [two constant four-sets](paired-foursets.md#two-constant-four-sets)
are again impossible. Indeed, of the two consecutive zero
records, at least one belongs to a triple with an opposite
four-set in $\mathcal X$. On any edge of one of the six-cycles
at least one extra point is one of the $u_i$. The argument
there needs an opposite four-set only for that zero triple.

It remains to show $P_I\cap A_J=\varnothing$ for disjoint marked
pairs $I,J$, where $A_J$ is the union of the intersections of
the entries at steps of our walk. A common name would force the
two collections at one step to be constant in distinct nonzero
records in column $I$. If both endpoints have an opposite
four-set in $\mathcal X$ this gives the contradiction directly.

Otherwise write the step as $D=G+z,E=F+u_i$ in some state,
exchanging sides and directions as needed, and put $j=1-i$.
All triples in $X_j$ have the same nonzero record $x$ since
they avoid $E$. The triple $F+u_j$ has the other record $y$
since it avoids $D$. In fact **all** triples in $Y_j$ must
have record $y$. If one differs, the collection at $G+u_i$,
which includes all triples of $Y_j$, varies with list $P_I+\{y\}$.
Every triple of $X_j$ must then meet $G+u_i$ in at least two
points. This would force $G+u_i\subset X_j$, impossible.
Thus we have the two forbidden constant four-sets here too.

Now [completing the selection](paired-foursets.md#completing-the-selection)
applies. The final contradiction only needs a single walk triple
with an opposite four-set, which exists on each six-cycle.
This proves the claim.

## The colors cannot exchange

Write $S(H)$ for the set of colors on the triples in a four-set
$H\in\mathcal X$. At each state put
$$
                U=S(X_0)\cup S(X_1),\qquad
                V=S(Y_0)\cup S(Y_1).
$$
Both sets have size at most two, since $F$ misses both $X_i$
and $G$ misses both $Y_i$. The two $X_i$ share a triple, so
one of their color sets is $U$. Similarly one of the $Y_i$
has color set $V$.

The sets $U,V$ are incomparable. Indeed if $U=S(X_i)$, the
triple $F+u_{1-i}$ has a color in $V$ outside $U$. The reverse
argument gives the other difference.

At a move the old and new values of $U$ intersect and have
union of size at most two. The same holds for $V$. We check
this when $F$ changes, writing $F=\{f,g\}$ with $f$ removed.
The intersections follow since $X_i,X'_i$ share at least a
triple, as do $Y_i,Y'_i$. For the union involving $V$ use $G$.
For that involving $U$ there are three cases.

* If $x$ is outside the three extra points, $U$ does not change.
* If $x=z$, then $Y_i$ stay fixed. For each $i$, the active
  pair $\{g,u_{1-i}\}$ misses both $X_i,X'_i$. Thus the two
  sets $S(X_i),S(X'_i)$ have union of size at most two.
  In fact in this case $U,U'$ have union of size at most two
  as well, as shown below.
* If $x=u_i$, only $X_i$ changes among the $X$ sets. The pair
  $\{g,u_{1-i}\}$ again misses both $X_i,X'_i$. The shared
  triple $G+z$ gives a color in both of these sets and in
  $S(X_{1-i})$. If $S(X_{1-i})$ has two colors then $U,U'$
  are equal to it. Otherwise its one color is already included
  in both sets under comparison.

For the case $x=z$, suppose $U,U'$ have union of size three.
Write $U=\{a,b\}$, $U'=\{a,c\}$ since they intersect. Both
shared triples $G+u_i$ must have color $a$. Take an index $i$
with $S(X_i)=U$. The comparison at this index forces $X'_i$
to be constant in $a$. So $S(X'_{1-i})=U'$, which forces
$X_{1-i}$ to be constant in $a$ as well. But $X'_i,X_{1-i}$
meet in just $G$, so they have disjoint triples, a contradiction.

The singletons and two-element sets of three colors form a
six-cycle under strict inclusion in either direction. At a
step each of $U,V$ stays fixed or moves one edge. At least one
vertex of the six-cycle is unused. Otherwise there are four-sets
constant in $a$ and in $b$, and one using both $a,b$. Every
four-set in $\mathcal X$ has an opposite triple. For one using
$a,b$ that triple must have color $c$. Thus every pair of the
four-set avoids a triple of color $c$. By the two-color bound
off a pair, the pair must lie in one of the two constant
four-sets. As in the
[constant-four-set argument](paired-foursets.md#two-constant-four-sets)
this forces the whole four-set to lie in one of them, impossible.

Cut the six-cycle at the unused vertex. The two positions
on the resulting path are never equal or adjacent, by
incomparability. Thus they preserve their order even if both
move. At the reversed state the same four-sets occur with sides
exchanged by uniqueness, so $U,V$ have exchanged. This
contradiction proves the path assertion.

## Vanishing for a symmetric directed coefficient

If $A$ is symmetric, $p$ vanishes identically. The formulas
[on singleton pairs](pair-parity.md#the-contribution-of-the-deficient-triples)
and [on empty lists](pair-parity.md#empty-pair-lists) give
$q=A$. In particular $q$ has even degrees in each argument.

On the graph of ordered states (1) with the indicated moves
choose one component from each reversed pair of components.
Write $r(G,F)=1$ on the chosen components and zero elsewhere.
Then $r+r^{\rm T}=q$. Also $r$ has even degrees in each
argument. Indeed all terms containing any fixed endpoint of
one pair with the other pair fixed are in one component
whenever present.

Consequently the sum in the interlacing test is zero. Write
it as the sum of $r(G,F)$ over **ordered** interlacing pairs.
The indicator of interlacing is the sum over the deletions of
one point of the indicator for an alternating three-point word
starting on the first side, by the
[end-deletion identity](rainbow-pairs.md#signed-faces-and-alternating-words).
Each term after deletion has even coefficient by the degree
property. This proves the theorem.
