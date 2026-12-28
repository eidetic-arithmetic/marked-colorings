# Contracting a block of names after ordered deletion

**Jason Gray and Nick Etz**

Mathematical research and writing assisted by OpenAI models.
Sol supplied small-block arguments, the second deletion and the
candidate for merging a name. The simultaneous cover, pivot and
incidence tests below specify which identities are needed.

[The order test](Pivot-Transfer.md#a-complete-order-test-on-one-side)
· [Rewriting two names](Two-Name-Rewrite.md#saturate-one-layer-and-leave-two-names-free)
· [Two old lifts](Stahl-Unrestricted-Appendix.md#6-rewiring-the-two-lifts-without-preserving-all-bare-occurrences)

## Keeping the names paid for by an order

Take $n=2k+2$, $k\ge3$, integer $u\ge1$, nonnegative integer marks
$e_i$ of sum $W$, and $W+2u+1$ actual names. The lists at $k$-sets
have size $u+e(S)$, with disjoint lists on disjoint sets.
Delete $x,y$ of marks $a,b$ and put $M=N-\{x,y\}$. At all
$(k-1)$-sets $A$ in $M$ write
$$
 d_A=u+e(A),\qquad X_A=P_{A+x},\qquad Y_A=P_{A+y}.
$$
Here **no mark is moved**. We aim to delete $a+b$ names while
supplying $d_A$ everywhere. The resulting problem is at the same
width and saving price, one rank lower.

Use the order test on the $X_A$ over **all** rows. Start with the
whole palette and remove any $c$ lacking two disjoint rows both
having $c$ and more than $a$ of the remaining names, including
$c$, in their $X$ lists. Let $C$ be the terminal set. Order $C$
first in any order and the other names in reverse removal order.
Delete the first $a$ entries of each $X_A$ and let $S_A$ consist
of all the remaining entries outside $C$. Then
$$
 S_A\cap S_B=S_A\cap Y_B=\varnothing\quad(A\cap B=\varnothing),
 \qquad |S_A|=d_A-\delta_A,\quad
 \delta_A=(|X_A\cap C|-a)_+ .                                    \tag{1}
$$
The second disjointness uses the opposite lifts. The first holds
since a removed name can survive only at rows where it was
counted in the order test when removed. If $C$ is empty the first
$a$ names globally can be discarded. Otherwise $|C|=a+r$ for
some $r\ge1$. Call a row active if $\delta_A>0$. At such a row
$S_A=X_A\setminus C$.

For disjoint $A,B$ let $i,j$ be the two remaining points of $M$.
Any name capable of serving **both** rows while respecting all
old bare occurrences on $M$ must be absent from the lists at
$A+i,B+j$ and at $A+j,B+i$. Each complementary pair leaves out
exactly $a+b+1$ names. In particular
$$
 |X_A\cap X_B|+|Y_A\cap Y_B|\le a+b+1,                            \tag{2}
$$
since these two sets are disjoint and every such lifted occurrence
respects all old bare occurrences. For active neighbors this gives
$$
 \delta_A+\delta_B+|Y_A\cap Y_B|\le r+b+1,\qquad
 \eta_A+\delta_B\le r,\qquad \eta_A=|Y_A\cap C|.                  \tag{3}
$$
The last bound follows from $Y_A\cap X_B=\varnothing$.

## A contraction at the first obstruction to every order

**Theorem.** If $b=0$ and $|C|\le a+1$, there is a contraction
discarding $a$ actual names. Every retained occurrence can be
taken from an old lift. In particular all old bare memberships of
the retained names are respected.

Only $r=1$ needs proof. Every active $X_A$ contains all of $C$.
On every active row with a disjoint active neighbor take $Y_A$.
These lifts avoid $C$ by (3), and are proper by (2) since $C$
uses up the whole allowance for shared names. At every isolated
active row add the same one name of $C$ to $S_A$. These rows meet
every active row. Inactive rows use $S_A$. Equation (1) supplies
all other disjointness checks. Thus all but one name in $C$ can be
discarded simultaneously.

Consequently at a least failing rank for width two and fixed
$u$, if the smaller rank is allowed, **every** ordered pair with
unmarked second point has at least $a+2$ terminal names.

## Two names and a simultaneous cover

Suppose $b=0$ and $r=2$. On active rows use the graph of
disjointness. Isolated active rows can keep $S_A$ and any
$\delta_A$ of the two residual names. Write $G$ for the remaining
graph, so that every vertex has a neighbor. By (3) every vertex
has $\eta_A\le1$. Write $\alpha_A$ for the unique member of
$C\setminus X_A$ when $\delta_A=1$ and leave it undefined when
$\delta_A=2$. Set
$$
 Z=\{A:\eta_A=1\},\quad
 H=\{AB\in E(G): A,B\notin Z,\ Y_A\cap Y_B\ne\varnothing\}.
$$
At $A\in Z$ denote the single name in $Y_A\cap C$ by $\beta_A$.
Then **all** neighbors $B$ of $A$ have $\alpha_B=\beta_A$.

Use the following rules on $G$.

* At a vertex of $Z$ with $\delta_A=1$ use $S_A$ and one
  residual name. With $\delta_A=2$ use $Y_A\setminus C$ and
  one residual name.
* Elsewhere use $Y_A$ or, at an endpoint of $H$, allow the
  alternative $S_A$ and one residual name.

Here the two remaining names of $C$ can be reassigned in full.
We retain the actual identities and old bare compatibility of all
names outside $C$.

**Cover criterion.** These rules contract the rank if and only
if $H$ has a vertex cover $I$ consisting of its endpoints for
which $G[Z\cup I]$ is bipartite. Every edge $AB$ of $H$ has
$\delta_A=\delta_B=1$, $\alpha_A\ne\alpha_B$, and exactly
one shared $Y$ name. If $i,j$ are its holes then
$$
 P_{A+i}\cap C=P_{A+j}\cap C=\{\alpha_B\},\qquad
 P_{B+i}\cap C=P_{B+j}\cap C=\{\alpha_A\}.                         \tag{4}
$$

Indeed (3) forces the two unit deficits and just one shared
name. Equal missing types would violate (2). The $a$ shared
$X$ names from $C$ and the one shared $Y$ name exhaust the
omissions at both bare splits. Each of the two missing types
therefore occurs on one side of each split. It cannot occur on
the side disjoint from an opposite lift containing it, proving (4).
A vertex with $\delta_A=2$ has no shared $Y$ name on any edge
by (3). Thus precisely the edges of $H$ must be covered by
switches. Equation (1) gives every other check outside $C$.
The one-name demands on $Z\cup I$ are exactly the bipartition
problem. This equivalence refers to the displayed rules only.

### Every pivot gives a bipartition on its complement

First $G[Z]$ is bipartite. On an edge in $Z$ both $\alpha$'s
are defined, and the ordered pairs $(\alpha,\beta)$ reverse.
Their entries must be different, since otherwise the two $X$
lists share $a+1$ names and the two $Y$ lists share the remaining
one. This contradicts (2). Order $C$ once and color by the order
of the entries. Isolated vertices can use either color.

In particular **if $H$ is empty, contraction always works**.
Here it is even possible to stay inside the old lifts. Use the
$X$ choices at all vertices of $Z$, giving a full row both
remaining names, since it has no neighbor in $Z$. On a nontrivial
component the two missing types alternate. Orient the two colors
to avoid the missing type on both sides, possible since the two
types are distinct. At an isolated one-hole row either available
name suffices. Isolated active rows outside $G$ are treated in
the same way.

Fix **any** point $p\in M$. Off $p$ take all of $Z$ there and
both endpoints of all $H$ edges wholly off $p$. These vertices
induce a bipartite graph in $G$. Indeed at each added vertex $A$
the value $\beta_A$ given by the singleton $P_{A+p}\cap C$
exists and differs from $\alpha_A$ by (4). Every neighbor $B$
off $p$ has $\alpha_B=\beta_A$, by disjointness of $A+p$ from
$B+x$. The ordered pairs on every edge again reverse and have
different entries.

In particular **if $Z$ is empty, contraction always works**.
Take one side of this last bipartition and all endpoints of $H$
through $p$. The first set covers every $H$ edge off $p$ and is
independent in $G$. The second is independent since its rows share
$p$. Their union is the required cover.

For the mixed case put $D$ equal to the $H$ endpoints through
$p$ together with the members of $Z$ through $p$. Fix one cover
of the off-$p$ edges of $H$ using their endpoints there, and
adjoin the off-$p$ members of $Z$ to this cover. On the induced
graph use the preceding bipartition. It extends over $D$, allowing
component flips, precisely when for each $v\in D$ all its neighbors
in the chosen graph can be given equal colors simultaneously.
These are binary equations in one flip per component. This is the
[signed block description](../../../papers/08-Graph-Coloring/Multicoloring-Extension/paper.tex#L318)
for **fixed** selected vertices. It leaves the choice of cover
open. A failure for one choice need not persist for the next.

## A second marked point and the price of a merge

Return to $|C|=a+1$ but allow $b>0$. At nonisolated active rows
the $Y$ lists avoid $C$ and any two on disjoint rows share at
most $b$ names. Apply the order test there to these lists with
threshold $b$. If its terminal set is empty we have proper
$d_A$-subsets. A nonempty terminal set has at least $b+2$ names,
since $b+1$ would require two disjoint witnesses sharing every
one. **At $b+2$ there are again proper subsets.** Keep the
second ordered tails outside that set. A remaining deficit of two
means the original $Y$ list contains the entire second terminal
set. It cannot have a neighbor of positive remaining deficit.
Supply any two of the set there. For a deficit of one there is a
unique missing type, different across any such edge by the bound
$b$ on shared names. Apply one fixed derangement of the terminal
set to the missing type at every one of these rows. This supplies
the required name from its original $Y$ list simultaneously.

Suppose such proper subsets are available. On isolated active rows
with $\eta_A\le b$ use any $d_A$ names from $Y_A\setminus C$.
Call the other isolated active rows rich. Use $S_A$ and a common
name $c\in C$ there. All remaining inactive rows use $S_A$.
Equation (1) and isolation prove properness. Thus we have paid
$a$. If $b=1$ and there are no rich rows, discard $c$ as well.

Take $b=1$ with rich rows, and let $z$ be the first name outside
$C$ in the original order. Such a name exists by the palette size.
Every disjoint neighbor $B$ of a rich row is inactive and has
$|X_B\cap C|\le a-1$, since the rich row uses at least two names
of $C$ on its old $Y$ side. Hence $S_B$ omits $z$. Every occurrence
of $z$ therefore meets every rich row.

**Incidence test for the merge.** If for every rich $A$ with
$z\in S_A$ there is a member of $Y_A\setminus X_A$, the full
contraction works. Replace $z$ there by that member. It is
outside $C$, since $X_A$ contains $C$. Every disjoint row uses an
$X$ subset, so the replacement is safe. Now rename every remaining
$z$ as $c$. Their supports meet across the two labels, and no
row had both. This pays $a+1$ names. The bare occurrences of
$c,z$ need not be preserved.

The condition is essential to this particular replacement when
a rich row uses both names. Merging immediately would leave the
row one short, even though every pair of supports meets. For
general $b$ each of the first $b$ names outside $C$ likewise
meets every rich row wherever it is used, since the upper bound
on a disjoint $|X_B\cap C|$ is $a-b$. To merge these names into
$c$ without any changes first would also require no simultaneous
occurrences of two merged names on one row, and no disjoint
occurrences on different rows. The order alone does not supply
those checks.
