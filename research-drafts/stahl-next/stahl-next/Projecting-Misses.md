# Projecting intersecting misses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Results

Take a partial proper three-coloring of five-sets on twelve points.
Call the uncolored sites misses. Throughout this note assume

1. the misses are pairwise intersecting,
2. every six-set contains a colored site.

For a miss $C$, color the edges of its seven-point complement
by the colors of their complementary five-sets there. This is
defined by assumption 1. Call $C$ **active** if some triangle
has three colors. A private face of $C$ is a four-set in $C$
contained in no other miss. Call the active misses without
private faces **exceptional**.

**There are at least 90 misses if any of the following holds.**

* All exceptional misses contain a common point.
* There are at most nine exceptional misses.
* The boundary columns of the exceptional misses are independent
  over $\mathbb F_2$ and at most six exceptional misses contain
  any given pair.

There is an [equality description](#all-equality-patterns-with-a-common-exceptional-point)
in all three cases. The second and third conditions force the
first. In particular, these results allow misses with no private
face and families with no common point at equality. Assumption 2
is automatic if at most five misses lack private faces, since
all six facets of a fully missed six-set would lack them.

## A coloring after deleting any point

For $t\notin C$ let $P_C(t)$ consist of the colors used on
five-sets in $C+t$. It is nonempty. The edge $tu$ in the
seven-point coloring avoids $P_C(t)\cup P_C(u)$ by disjointness.

If $C$ is active, each $P_C(t)$ is a singleton. Indeed at the
three vertices of a rainbow triangle the incident triangle
colors force three distinct singletons. A doubleton anywhere
else would have full union with one of them. Write $c_C(t)$
for the single color, and $s_i(C)$ for its multiplicity.
Conversely any choice of a color from each $P_C(t)$ that uses
all three colors gives a rainbow triangle, by taking one point
of each color. For an active miss the rainbow triangles are
therefore precisely these transversals.

Fix a point $y$. Off $y$ keep all ordinary colored sites and
color each ordinary miss $C$ by any color in $P_C(y)$. This
is a full proper three-coloring of the eleven remaining points.
Indeed an originally colored ordinary site disjoint from $C$
also avoids $C+y$, and two originally missed sites meet.

Write $\mathcal R_y$ for the ordinary four-sets seeing three
colors after this completion. By the
[sharp rainbow theorem](Signed-Pairs.md#the-result),
$|\mathcal R_y|\ge90$. Those four-sets $B$ whose $B+y$ is missed
correspond exactly to the active misses containing $y$. In
fact the color at $B+t$ in the completion belongs to
$P_{B+y}(t)$, regardless of whether $B+t$ was already colored.

## Paying for the additional four-sets

Suppose $B\in\mathcal R_y$ and $B+y$ has original color $i$.
Use a transversal $t_i,t_j,t_k$ at $B$ in the completion.
Let $A$ be the four ordinary points left outside $B$ and the
transversal. By disjointness $A+t_h$ has completed color $h$
for each $h$. Thus $C=A+t_i$ was missed, since it is disjoint
from $B+y$. Both $B+t_j,B+t_k$ were originally colored, being
disjoint from $C$. This gives a rainbow triangle $y,t_j,t_k$
for $C$.

Assume every exceptional miss contains $y$. The active ordinary
miss $C$ has a private face $C-z$. All three sites extending
$C-z$ by $y,t_j,t_k$ were colored. Their colors are forced by
the three opposite witnesses at $B$. Hence $D=B+z$ is also
an active ordinary miss. It has a private face as well, which
must be $B$. Indeed if $D-w$ is private, its extensions by the
three points are forced by the witnesses at $C-z$. This forces
$(C-z)+w$ to be missed, so $w=z$. Here we use the same
[private-face comparison](Rainbow-Fans.md#the-graph-and-the-spare-point)
in both directions.

Different such $B$ give different $D$. To see this, $D$ has
only one private face by the comparison with $C-z$ just given.
Together with the active misses through $y$ this proves 90.
It also shows that at equality every miss is active.

## A count without a common exceptional point

For an original four-set $B$ let $n_i(B)$ be the number of its
extensions in color $i$, and $z(B)$ the number missed. Sum over
$B$ with all three $n_i$ positive. If $m$ is the number of active
misses, then
$$
 \begin{split}
 1080\le\sum_y |\mathcal R_y|
   &=5m+\sum_B\left(8-z(B)-[z(B)=0]\#\{i:n_i(B)=1\}\right),\\
 \sum_B\prod_i n_i(B)&=\sum_{C\text{ active}}\prod_i s_i(C)\le12m.
 \end{split}                                                   \tag{1}
$$
The first equality follows because every additional four-set
already sees all three original colors, as the witnesses
$y,t_j,t_k$ above show. If $B+y$ has color $i$, each missed
$B+t$ is active, by a transversal at $B$, so its completed
color is $i$. Thus $B$ contributes precisely when
$n_i(B)+z(B)\ge2$. For the second identity pair $B$ with the
miss $C$ complementary to its union with a transversal. In
reverse this transversal gives a rainbow triangle at $C$.
Three positive counts of sum seven have product at most 12.

## All equality patterns with a common exceptional point

At equality, off $y$ the family $\mathcal R_y$ is the entire
product obtained by taking $a_i$ points in each of three
disjoint blocks $S_i$ of sizes $2a_i+1$, with
$(a_1,a_2,a_3)=(2,1,1)$. The completed colors on extensions of
these vertices agree with the extended blocks. This is the
[product conclusion](Signed-Pairs.md#pairing-the-two-orientations).

Choose one block $S_i$ and a family
$G\subseteq\binom{S_i}{a_i}$ whose induced disjointness graph
is a matching covering $G$. It may be empty. Start with all
misses $y+E+Y$, where $E$ takes $a_i$ points in this block
and $Y$ takes $a_j$ points in the two other blocks $j$.
For every $E\in G$ and every $Y$, replace that miss by
$$
                     (S_i\setminus E)\cup Y .                    \tag{2}
$$
These are precisely the possibilities.

Indeed let $B=E\cup Y$ be an additional four-set with $B+y$
in color $i$. Every ordinary site $(S_i\setminus E)\cup Y'$
where $Y'$ is disjoint from $Y$ has completed color $i$ and
is disjoint from $B+y$. Hence every one was missed. The
bipartite graph on two copies of the choices of $Y$, joining
disjoint choices, is regular and connected. On each block
the disjointness graph is connected since single exchanges
can pass through a common disjoint set. It has an odd closed
walk by taking cyclic intervals of length $a_j$ in steps of
$a_j$ on $2a_j+1$ points. Thus in the two factors one can
choose walks of either parity and extend to equal lengths by
backtracking. This also gives connectedness on two copies.

Therefore the ordinary sites forced missing by additional
four-sets at fixed $i,E$ are at least as numerous as those
four-sets, with equality only for all or none of the choices
of $Y$. Indeed count the edges from a subset of the first
copy to its neighborhood. Equality would allow no further
edges into the neighborhood. Distinct $i,E$ force disjoint
lists of ordinary misses by their block counts and their
$i$-block intersections. At equality the number of additional
four-sets is exactly the number of ordinary misses. Hence only
whole lists occur. Two different colors supplying such lists
would prescribe two colors for one $B+y$ by taking both fixed
block intersections. This proves (2) for a single $i$ and
some $G$.

For an ordinary miss in (2) deleting a point of $Y$ never gives
a private face, since a different point of the same block
can replace it. Deleting a point of $S_i\setminus E$ leaves
$E'\cup Y$ with $E'$ disjoint from $E$. This is private exactly
when $E'$ belongs to $G$ and has just one disjoint partner
in $G$. Every ordinary miss has such a private face. Thus every
vertex of the induced graph has a neighbor of degree one,
which forces the entire graph to be a matching.

Conversely use the strict majorities on the two other blocks
first. On remaining sites the other blocks meet their limits
or fall below them. Use color $i$ on any such site with at
least $a_i+1$ points in $S_i$, except for (2), and also on
$y+E+Y$ for $E\in G$. The latter sites all meet one another,
and a disjoint ordinary site still eligible for color $i$
would have to be one of (2). This gives the required coloring.
Misses through $y$ meet every ordinary miss by the $i$-block
intersection, and ordinary misses meet by majority. No six-set
is fully missed. Without $y$ its facets cannot all have the
fixed ordinary block counts. With $y$, if its ordinary facet
is missed, dropping a point from one of the two other blocks
leaves a covered site. The matching condition gives the required
private faces off $y$.

For example take a five-point block and put just two disjoint
pairs in $G$. The remaining through-$y$ misses have no common
point except $y$, and there are also ordinary misses.

## An alternating matrix on the active misses

Write $M$ for the active misses and $\partial$ for their boundary
matrix over $\mathbb F_2$. Its column at $C$ has ones at the five
four-sets contained in $C$. Define a matrix $Z$ with rows $C\in M$
and columns the four-sets $B$. Put $Z_{C,B}=1$ when $B$ is disjoint
from $C$ and the remaining three points form a rainbow triangle
at $C$. Each row is nonzero.

**The matrix $\partial Z$ is symmetric with zero diagonal.**
It is supported on disjoint pairs $A,B$. Write $Q$ for the
remaining four points. The entry counts modulo two the choices
of $u\in Q$ such that $B+t$ for $t\in Q-u$ see all three colors.
Indeed $A+u$ is then automatically missed by properness, and
the triangle makes it active. If all four $B+t$ are colored,
the count is zero or two. Thus an odd count requires the other
site $B+u$ to be missed. Then each $A+t$ for $t\in Q-u$ is
colored by disjointness from $B+u$, and must have the color of
$B+t$ by comparison with the other two witnesses. This proves
symmetry.

If the exceptional columns are independent then so are all
columns of $\partial$, since a private row excludes its column
from any dependence. In this case let $L\partial=I$ and put
$$
 K=L(\partial Z)L^{\mathsf T}=L Z^{\mathsf T},
 \qquad
 Z=K\partial^{\mathsf T}.
$$
Here $\partial Z$ is alternating, so $K$ is alternating as well.
Each row of $K$ is nonzero.

A cycle of $d$-sets is a collection in which every $(d-1)$-set
occurs evenly often. A cycle all of whose members contain a
particular point is empty, by deleting that point. In any cycle,
taking the members containing a fixed set $S$ of size less than
$d$ and removing $S$ again gives a cycle, by checking the faces
containing $S$. For $K$ we have a similar property. For each
$C\in M$ and nonempty proper subset $S$ of $C$,
$$
                   \{D\setminus S:S\subseteq D,\ K_{C,D}=1\}
                   \quad\text{is a cycle}.                      \tag{3}
$$
Indeed $Z_{C,B}=0$ whenever $B$ contains $S$.

The exceptional misses are **exactly** the endpoints of pairs
with $K_{C,D}=1$ and $|C\cap D|\ge2$. For such a pair every
four-set in $D$ meets $C$, so a private face in $D$ would give
a forbidden one in row $C$ of $Z$. The same applies in reverse.
Conversely if $C$ is exceptional and all its neighbors in $K$
meet it in one point, pick a point $x$ of such an intersection.
Since $C-x$ is not private, $(C-x)+u$ is also missed for some
$u\notin C$. Every neighbor meeting $C$ at $x$ must therefore
contain $u$. This contradicts (3) for $S=\{x\}$, a nonempty
cycle all of whose members contain $u$.

## Small supports

We give the elementary cycle bounds used here. Every nonempty
cycle of $d$-sets has at least $d+1$ members, by taking one set
and the distinct partners needed at its $d$ faces. At equality
it consists of all $d$-subsets of a $(d+1)$-set. Indeed if the
partners of $F$ are $F-x+u_x$, pairing the face
$F-\{x,z\}+u_x$ requires $u_z=u_x$ for $z\ne x$.

For $d\ge2$ any nonempty cycle other than a single such boundary
has at least $2d$ members. This follows by induction starting
with graph cycles. If the cycle at some point $v$ after removing
it is nonempty and is not a single boundary, it has at least
$2(d-1)$ members. There must also be at least two members
avoiding $v$. In fact, if there were just one, deleting $v$ in
the members containing it would give exactly the boundary of
that one member. Otherwise every nonempty cycle at a point is
a single boundary. Take one at $v$ on a $d$-set $F$. For $u\in F$
the members containing both $v,u$ after deleting $u$ already
use all of $F-u+v$ since $d\ge3$. The boundary at $u$ therefore
also supplies the member $F$. This gives a whole boundary, and
any nonempty remainder is another cycle.

Consequently independence holds if at most nine misses are
exceptional. A dependence could use only exceptional columns,
and a six-point boundary would violate assumption 2.

Assume independence. For a pair or triple $S$ contained in the
intersection of two neighbors in $K$, restrict $K$ to the indices
containing $S$ and discard zero rows and the corresponding
columns. Denote the remaining indices by $M_S$. They are
exceptional. This alternating matrix has rank at least two,
by a nonzero two-by-two principal minor. Its rows are cycles
after removing $S$, by (3). In particular

* at least two members of $M_S$ avoid any one further point,
  since restriction to the members avoiding it is injective on
  the cycle space,
* $|M_S|\ge5$ for a triple $S$, and $|M_S|\ge7$ for a pair $S$.

Indeed choose two independent rows. In their supports and the
support of their sum every used index occurs twice. The three
nonzero cycles have sizes at least three for triples $S$ and
four for pairs $S$. In the latter case equality at six indices
would give two different tetrahedron boundaries sharing two
triangles, which already determine the same tetrahedron.

This proves the result when no pair occurs in seven exceptional
misses. In fact there are then no exceptional misses at all.
Now suppose there are at most nine. A triple $S$ as above would
require at least eleven, five containing $S$ and two more for
each of its pairs avoiding the third point. Thus every
intersection of size at least two on an edge of $K$ has size
exactly two.

For such a pair $S$ one now has $|M_S|\ge8$. Choose neighbors
$C,D$ witnessing $S$. The restricted row at $C$ supplies at
least four triples after removing $S$, all avoiding $C\setminus S$.
The restricted row at $D$ contains $C\setminus S$ and three
distinct partners at its three edges, giving four more triples.
If a different pair occurred, at least two of its indices would
avoid a point of $S$ outside that pair. This would require at
least ten exceptional misses. Hence all exceptional misses
contain one fixed pair, completing the proof.

## A version allowing some disjoint misses

Here is another sufficient hypothesis replacing both assumptions
at the start. Suppose that for one point $y$ the misses avoiding
$y$ are pairwise intersecting and each has a private face among
**all** misses. Then there are at least 90 misses, with exactly
the same equality description (2).

Indeed complete off $y$ as before. A private face of each
ordinary miss extends by $y$ to a colored site, so the needed
palettes are nonempty. Charge each $B\in\mathcal R_y$ with
$B+y$ missed directly to that miss. For an additional $B$ the
two sites $B+t_j,B+t_k$ disjoint from the ordinary miss $C$
are ordinary, so again both are colored. The private-face
comparison uses only ordinary misses $C,D$, giving the same
injection. At equality every through-$y$ miss is charged and
every ordinary miss occurs in the injection. The product and
regular bipartite graph proof now applies unchanged.
