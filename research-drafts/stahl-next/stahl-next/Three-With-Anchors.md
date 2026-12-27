# Three checkerboard directions and two fixed exchanges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A local crossing

Use three pairs of points and, outside them, disjoint two-sets
$R,B$. At a vertex $x$ of the three-cube select the transversal
specified by $x$. A row labeled $S$ adds a fixed two-subset of
$R\cup B$. Write $h_S(x)$ for the color of the resulting five-set.
Other fixed points common to all the sets may be suppressed.

**Lemma.** Suppose
$$
                  h_R(x)=h_B(x)=\chi(x),
$$
where $\chi$ is a checkerboard coloring of the three-cube. Then
for some $x$ there is a five-exchange geodesic from row $R$ at
$x$ to row $B$ at $\bar x$, with just one color change. Here
$\bar x$ denotes the antipode. All other colors may be arbitrary,
including those outside the transversals.

In row $B$ make one [diagonal choice per square](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality).
Call $x$ good if we can go to $\bar x$ in that row by a chosen
diagonal and an ordinary flip, in either order. If $x$ is bad,
no diagonal is available at either $x$ or $\bar x$.
Every neighbor of either vertex then has an available diagonal,
since flipping one of its directions reverses its status.
Thus at most one opposite pair is bad.

Fix a mixed pair $S$ containing one point of each of $R,B$.
Under failure of the lemma,
$$
                     h_S(x)=1-\chi(x)
                     \qquad\text{for every good }x.             \tag{1}
$$
Otherwise switch from $R$ through $S$ to $B$ at $x$ and then
use the good route. Choose an opposite pair $u,\bar u$ containing
all the bad vertices. The other six vertices are good and form
a cycle with edge directions $1,2,3,1,2,3$ after relabeling.

Orient all cube edges in two ways, called $A$ and $C$.
For $A$ consider the step from $R$ to $S$ together with a flip
in direction $i$. At the two ends $x,x^i$ of the cube edge, we can
go from $R$ at $x^i$ to $S$ at $x$ in two exchanges. Choose as
intermediate set the one retaining both points of the $i$th pair
and just the common point of $R,S$ from the anchors. This set is
the same in both orientations of the cube edge. Put the head of
the edge at $x$ if this intermediate set has color $1-\chi(x)$.
Define $C$ the same way using $S,B$. Thus at any vertex $x$
satisfying (1), an incoming $A$ edge in direction $i$ permits a
monochromatic switch from $R$ at $x^i$ to $S$ at $x$. An incoming
$C$ edge in direction $j$ permits the switch from $S$ at $x$ to
$B$ at $x^j$.

At a vertex satisfying (1), incoming $A,C$ edges in distinct
directions give the desired path. Indeed make the two switches
and finish with the third flip in $B$. At two consecutive
vertices of the six-cycle, an incoming $A$ at one along the
preceding edge and an incoming $C$ at the other along the
following edge also suffice. Switch to $S$, traverse the cycle
edge within $S$, then switch to $B$. The three directions are
distinct, and only the ordinary step changes color. This works
also with the two endpoints interchanged.

Consequently under failure both orientations on the six-cycle
are cyclic and in the same direction. Indeed let $a_j,c_j$ be
the indicators that edge $j$ points forward in the two
orientations, indexed cyclically. The preceding two tests give
$$
          a_j\le c_{j+1},\quad c_j\le a_{j+1},\qquad
          a_j\le c_{j+2},\quad c_j\le a_{j+2}.
$$
All four sets of inequalities are equalities by summation, proving
the assertion. The third edge at each cycle vertex must point
outward in both orientations, since it cannot give a distinct
incoming direction there.

In particular every edge at $u$ is incoming in both orientations.
The single-vertex test now gives a path if $h_S(u)=1-\chi(u)$.
In the remaining case switch from $R$ at $u$ to $S$ at $u$ and
then flip any direction $i$ to $w=u^i$. Both steps preserve color
by (1) at $w$. Take the $C$ switch to $B$ using the incoming cycle
edge at $w$, whose direction differs from $i$. Finish with the
remaining ordinary flip in $B$. Only this last flip changes color.

## Four odd blocks and three even blocks

The [single-section theorem](Two-Linear-Factors.md#the-antipodal-result-on-a-single-section)
also holds with **seven blocks, four of them odd**. In its proof
the [balanced product result](Even-Mixed.md#from-component-parity-to-actual-paths)
applies through seven blocks. Therefore it remains only to handle
the case where the section depends just on the three even blocks,
and the induced coloring on those blocks is antipodal.

Use the [optimized matching](Quadratic-Sections.md#charging-components-to-distinct-blocks)
on those three blocks. If just one component has odd change sum,
the same proof as for two even blocks applies. Otherwise there
are three. Do all exchanges on the odd blocks except the two
reserved exchanges from $R$ to $B$, and use the
[independent orientation construction](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality)
on the even blocks. The monochromatic prefix ends with three
outstanding pairs in the even blocks, in any orientation $x$
we choose. Its terminal color in row $R$ is checkerboard in $x$.
Row $B$ has the same colors there, by taking complements and
using antipodality on the even blocks. The lemma supplies the
last five exchanges.

By [adding one point](Two-Linear-Factors.md#a-tight-path-on-odd-ground)
the one-change tight-path result on $2k+1$ points thus holds for
a single section on up to six blocks with three odd sizes as well.
