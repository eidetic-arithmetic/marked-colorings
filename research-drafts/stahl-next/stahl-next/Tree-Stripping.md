# Removing paid directions by relabeling on a tree

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sufficient condition for removing a pair

Consider the [matching reduction](paired-steps.md#the-two-diagonals-of-a-square)
in odd dimension $m\ge3$, with equalized weights $s_i$, palette size
budget $N=2r+1$, $r=\sum_i s_i+d$ and $d\ge1$. Suppose that the sum
of the signs of membership is the parity character $h$ up to an
overall sign, which we include in $h$. Write
$$
       B(x)=\{c:f_c(x)\ne h(x)\},\qquad
       M_i(x)=B(x)\cap B(x^i),\quad
       P_i(x)=[N]\setminus(B(x)\cup B(x^i)).
$$
Thus $B(-x)=B(x)$ and $|B(x)|=r$. The endpoint palettes have
distance $2|M_i(x)|+1$, whence
$$
             |M_i(x)|\le s_i,\qquad |P_i(x)|=|M_i(x)|+1 .
$$

Suppose some $i$ satisfies
$$
    |M_i(x)|=s_i,\qquad
    M_i(x)\cap M_j(x)=\varnothing\quad(j\ne i)                 \tag{1}
$$
at every vertex. Then by relabeling the names we can arrange that
$s_i$ opposite pairs of signs are signed copies of coordinate $i$.
The edge distances and the sizes of all local intersections
$M_j(x)\cap M_k(x)$ are preserved. Deleting these pairs therefore
gives the same problem with $s_i$ replaced by zero, all other
weights and $d$ unchanged. In particular the conclusion uses no
smallness assumption on $s_i$ or restrictions on the unremoved
directions.

## The two trees

Parameterize the $i$-edges by $z$ in the cube of the remaining
$m-1$ bits. Write $M(z),P(z)$ for the two sets on this edge.
Every neighbor $w$ of $z$ satisfies
$$
                        M(z)\subseteq P(w).
$$
Indeed a name negative at both endpoints relative to $h$ must be
positive at both corresponding neighbors, by (1).

Take the map sending even $z$ to $M(z)$ and odd $z$ to $P(z)$,
using parity of the number of minus signs. Its edges are inclusions
of sets of sizes $s_i,s_i+1$. This graph has no four-cycle since
two distinct smaller sets have at most one common larger neighbor.
The map thus lifts to a tree by recording reduced walks from a
fixed root. A square maps to a walk reducible by immediate reversals
and all cube walks with fixed endpoints are related by square
moves and reversals. Opposite $z,-z$ have the same lift. They have
the same image since $m-1$ is even. The image walk from $z$ to
$-z$ followed by its antipode repeats itself and reduces to the
empty walk, so already the first walk reduces to the empty walk.
Indeed a nonempty reduced closed word, after peeling mutual reversals
from its ends, retains a nonempty cyclically reduced part whose
square cannot reduce away.

Use the finite subtree visited and root it at a node of smaller
size, whose set we denote by $A$. Assign a permutation of $[N]$
to each node as follows. Use the identity at the root. At a larger
node copy the permutation of its parent. At a smaller child with
set $D$ of a larger node with set $E$, let $D'$ be the set at its
grandparent. Both $D,D'$ are subsets of $E$ of codimension one.
Use the parent's permutation composed on the right with a permutation
supported in $E$ that takes $D$ to $D'$. Thus
* the assigned permutation takes every smaller node's set to $A$,
* on any edge with larger set $E$, the two permutations differ
  on the right only by a permutation supported in $E$.

Relabel the names at both endpoints of the $i$-edge $z$ by the
permutation assigned to its lifted node. This preserves $B(-x)=B(x)$.
It also takes each $M_j(x)$ to its image under the permutation
used at $x$, for **every** $j$. This is immediate for $j=i$.
For $j\ne i$, compare the permutations at neighboring $i$-edges.
Their possible difference acts only inside the set $E=P(w)$ at
the larger node. These names are absent from both $B$ sets at
$w$. Thus the two $B$ sets being intersected for $M_j(x)$ still
have no common name there after relabeling, and on all other
names the permutations agree. This proves the assertion and
preserves all the required local sizes.

Now $M(z)=A$ for all even $z$, so $P(z)\supseteq A$ for all
odd $z$. Repeat the construction with parities reversed. The
smaller sets $M(z)$ at odd nodes and larger sets $P(z)$ at even
nodes all avoid $A$, so all permutations in this second construction
fix $A$ pointwise. We obtain a fixed set $A'$ of size $s_i$,
disjoint from $A$, with $M(z)=A'$ on odd nodes. Consequently all
names of $A$ are negative relative to $h$ on even nodes and positive
on odd nodes, with the reverse pattern for $A'$. Multiplication by
$h$ gives signed coordinates $i$ with opposite signs in the two
groups, proving the assertion. Deleting the two groups removes them
only from $M_i$ among all the $M_j$.

## Where a saving must have extra distance loss

In a saving there must be an edge strictly shorter than its bound,
or there must be a name negative relative to $h$ at a vertex and
at two distinct neighbors. Otherwise (1) applies successively to
all paid directions by the preservation just proved. We are left
with $2d+1$ names and all edge distances one, impossible by the
[reduced-walk argument](Fractional-Parity.md#why-exact-alignment-cannot-work-with-integer-multiplicities).

In the second case, with all edges at their bounds, **some square
has sum of diagonal distances at most $2(L_i+L_j)-4$**, where
$L_i=2s_i+1$. To see this take the indicated vertex $x$ and
neighbors $x^i,x^j$. Their common negative name changes on both
steps through $x$. Each step out of $x$ changes one more name of
sign $h(x)$ than of opposite sign. If the two steps also change
a common name of sign $h(x)$, their diagonal through $x$ saves
at least four by the two repetitions. Otherwise the diagonal
$x^i,x^j$ saves at least two. The other diagonal cannot be shortest
through both intermediates. Indeed if it were, every changing
name on this square would be a monotone bit between $x$ and
$x^{ij}$. A common change at $x$ of sign opposite to $h(x)$
then contributes with the wrong sign to the alternating sum of
the four sizes. More explicitly, the size sum at $x,x^{ij}$
minus the sum at $x^i,x^j$ equals $2h(x)$. For a monotone bit
a nonzero contribution can come only from a common change at
$x$ or a common change at $x^{ij}$, contributing the sign of
the name there. The common changes at $x$ contribute at most
$-1$ in units of $h(x)$. Since the two paths around the square
have the same length, the number of common changes at $x^{ij}$
equals that at $x$. Thus the combined contribution is at most
zero in these units. This contradiction proves the extra saving
of at least two on the other diagonal too.

## A support parameter independent of the original weights

Still suppose the sum of signs equals parity up to sign. Let $t$
count just the paid directions with at least one short edge or with
$M_i(x)\cap M_j(x)\ne\varnothing$ for some $x,j\ne i$.
Even if every direction was initially paid, the price bounds for
[$t$ weighted pairs](sparse-directions.md#the-result) and
[staggered paths](Staggered-Paths.md#theorem) now apply using this
smaller $t$. Indeed remove all the other paid directions by (1),
one after another. The remaining signs still provide a saving for
the remaining pair weights if the original signs did. The
intersection requirement on each edge follows directly from the
two middle sizes and the distance bound. Thus the signs give
palettes for the retained sets by using any required number of
names common to the two endpoints of each edge.
