# No reversal on the three remaining names

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the active family, weights on five marked points and $W+3$
available names of [three disjoint triples](five-blocks.md#theorem).
Do **not** assume that the three disjoint triples exist.

If $W=0$, no ordered pair of disjoint active triples can reach
its reversal, changing one triple at a time through an active
four-set avoiding the other.

More generally, fix disjoint groups $R_i$ of $w_i$ names. The
same conclusion holds for a path on which every triple $D$ in
either position satisfies
$$
       R_i\cup R_j\subseteq M_{ij}(D),\qquad
       M_{ij}(D)\setminus(R_i\cup R_j)\subseteq
                      N\setminus\bigcup_k R_k
                    \quad (i\ne j).
$$
No condition of this form is needed at any other site.

Without any assumption on the groups or weights, a reversal
requires a marked pair $ij$ with at least two different lists
of size $w_i+w_j+2$ at varying steps. In this column, at some
position the two triples have **equal palettes**. Indeed if all
columns used at most one list each, every column would see at
most one spare name on the path. For a column with a varying
step this follows by following one position on the doubled path,
using the reversed positions in the second half. For any other
column each position is constant, and reversal equates the
constants. The graph of disjointness on the triples of the path
is connected, since consecutive edges share a vertex. It is
nonbipartite since a move would preserve the part of each
position. One stationary triple has an opposite active four-set,
contradicting [the majority theorem](five-majority.md#theorem).
Now use the [simultaneous value theorem](triple-lifts.md#a-simultaneous-value)
for that column, with the [lists on pairs](five-blocks.md#pairs-that-exclude-one-label).

## A change from equality

In that same column $I$, follow the path from a simultaneous
value $P_0$ until the first change, appending the reverse
positions' path if necessary. One can always take such a change.
If all steps keep the value, choose a varying step and detour
through one of the other triples of its four-set. Thus for some
active four-set $X$ with stationary triple $B$,
$$
    M_I(B)=P_0,\qquad
    \bigcup_{A\subset X,\ |A|=3} M_I(A)=P_0\cup\{x\}
$$
for one name $x$ outside $P_0$. Then $x$ occurs at **all three**
sites $X+h$ for $h\in T\setminus I$.

Indeed fix such $h$ and let $J=T\setminus(I\cup\{h\})$.
The entry $M_J(B)$ avoids $P_0\cup\{x\}$. The palette at
$X+h$ avoids both $M_J(B)$ and $P_0=M_I(B)$, so is their
entire remaining complement by the sizes. This proves the
claim. On any active trace of size two or three avoiding $X$,
no entry can now use $x$. Its marks would have to include
all three points outside $I$ and also meet $I$ by the
occurrence at some $A+I$.

## Three choices on marked pairs

Suppose there is a reversal with the indicated groups, taking them
empty in the unweighted case. For any triple $D$ in a position,
write $f_I(D)$ for the one remaining name on the marked pair $I$
after removing its two groups. Use residues modulo three for the
three names. For disjoint triples $D,E$ in the path and disjoint
marked pairs $I,J$, we have $f_I(D)\ne f_J(E)$.

In every column $I$, follow the first triple through the path,
then the second. The total displacement of its remaining name
by signed unit steps modulo three, ignoring repetitions, is
**zero as an integer**. Indeed the [tree theorem](triple-lifts.md#theorem)
applies to its full palettes. A varying list containing two
different palettes on the path contains their two groups and
only two further names. Thus on the part of the tree used for
changes of the remaining name, a passage through a list simply
connects two vertices. The signed steps cancel on backtracks.

Take a stationary triple $B$ of a step through $X$.
The ten values $f_I(B)$ use at most two names. In fact the
palette at $X+h$ avoids the four other groups by comparison
with $B$ and pairs avoiding $h$. Thus at least one remaining
name is absent from all pairs avoiding $h$. If all three names
occur, the intersections of the edges carrying the individual
names therefore cover the five points. Each intersection has
size at most two, so two would have size two, giving only one
edge each. The remaining eight edges have empty intersection.
This proves the assertion.

## Winding in a marked pentagon

Choose a cycle $I_0,\ldots,I_4$ of marked pairs with neighbors
disjoint, for example $12,34,15,23,45$. At each ordered pair
$(A,B)$ along the path, read the ten names
$$
    f_{I_0}(A),\ f_{I_1}(B),\ f_{I_2}(A),\ \ldots,\
    f_{I_4}(A),\ f_{I_0}(B),\ \ldots,\ f_{I_4}(B)
$$
cyclically, alternating positions. Sum the signed unit steps
along this ten-cycle. At a state with stationary triple $B$ as
above, the sum is zero. Between successive names from $B$ the
two-step contribution is zero for identical ends. For different
ends the middle is forced, and the two directions between the
two names of $B$ occur equally often.

During a move, changes of individual entries can be carried out
one at a time because neighboring entries stay fixed. When an
entry changes by signed unit step $s$, both neighbors must have
the third name. The signed increment on the edge entering the
entry changes by $-2s$, and on leaving by $2s$. Thus the full
sum stays zero throughout.

Let $H$ be the sum on the first five edges, starting at
$f_{I_0}(A)$ and ending at $f_{I_0}(B)$. It is odd. Over the
path it changes to its negative by the exchange, since the two
halves sum to zero. Write $L_A,L_B$ for the signed displacements
in column $I_0$ of the two positions. The endpoint increments
give
$$
                    -2H=2L_A-2L_B .
$$
But $L_A+L_B=0$ by the tree theorem. This would make $H$ even.
The contradiction proves the theorem.
