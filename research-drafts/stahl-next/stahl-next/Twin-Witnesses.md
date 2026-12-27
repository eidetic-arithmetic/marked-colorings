# Counting exchange rectangles with a repeated color

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Ninety through two inactive partners

In a partial proper three-coloring of the five-sets of twelve
points, assume every six-set contains a colored site. At each
active miss impose the [two active hypotheses](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Thus its six-set extensions have colors, unique on each such
extension. Two different extension colors require a labeled
exterior pair. For each point deleted from the miss, the
replacements giving misses have at most one extension color.

**If each inactive miss is disjoint from at most two other
inactive misses, there are at least 90 misses.** The two
partners may differ in just one point. The number of active
partners is unrestricted. Equality holds even without any
private face by the [six-point example](Monochrome-Swaps.md#the-theorem).

We exclude [a failed crossing](Witnessed-Exchanges.md#at-a-failed-crossing)
below 90. This suffices by the
[closed transitions and weighted cube proof](Witnessed-Exchanges.md#a-sharp-bound-allowing-arbitrary-inactive-palettes).
The restrictions on the inactive graph in that proof are
used only to exclude such a failure.

## Witnesses at one edge

Throughout, partners and degrees refer to the disjointness
graph on the inactive misses. Use colors $1,2,3$. Call an edge
$C,D$ with unused points $j,k$ **aligned** if there are rainbow
witnesses on both sides with matching colors. More explicitly,
$C+j,D+j$ show 2 and $C+k,D+k$ show 3. Some $s\in C$ gives
$C-s+j,C-s+k$ of colors $2,3$ and $D+s$ showing 1.
The symmetric requirement holds for some $y\in D$.
A failed crossing supplies an aligned edge. We specify the
unused points in color order $2,3$.

A point $s\in C$ is good for the pair if $C-s+j,C-s+k$
are both colored. Similarly define goodness on $D$. We use
the following consequences of
[witness propagation](Witness-Propagation.md#the-two-sets-of-good-witnesses),
which takes precisely these initial witness data.

* There are at least four good points on each side. At a good
  point $s$ the two colors are $2,3$, and $D+s$ has only color
  1. Indeed the argument there charges every bad point to an
  additional inactive partner and here there is at most one.
* If $r\in C$ is bad, after interchanging the two tips and
  their colors if necessary, $P=C-r+k$ is the other partner
  of $D$. The edge $P,D$ is aligned with tips $j,r$. In this
  case say that $r$ repeats the color of $k$. The set $D+r$
  shows 3. All four $s\in C-r$ give
  $C-r-s+j+k$ of color 2. Indeed the
  [propagation proof](Witness-Propagation.md#a-missing-witness-forces-another-distinguished-edge)
  applies to every such $s$, since at $D$ the only recorded
  pairs are $jk,jr$. In particular the label of $rs$ is 2.
  Equivalently $s$ is good in $P$ with tips $j,r$.
* If two partners of $D$ differ by one exchange and both edges
  are aligned, the differing point on each side is bad because
  the other partner is missed. All remaining points of each
  partner are therefore good.

These statements are symmetric in $C,D$ and under color
permutation. In the applications we keep color 1 fixed.

## One and two exchanges

Let $X\subseteq C$, $Y\subseteq D$ consist of good points for
an aligned pair. At a cell $(x,y)\in X\times Y$ take
$$
                      E=C-x+y,\qquad F=D-y+x .
$$
Each can only use color 1, by the witnesses on removing the
opposite point. Thus at least one is missed. Call the cell
selected for this pair if one is colored.

At a selected cell the missed site is active. The witnesses
of colors 2 and 3 persist on removing any point of
$X-x+y$ in $E$ or $Y-y+x$ in $F$. This is the
[single-exchange argument](Witnessed-Exchanges.md#witnesses-persist-after-an-exchange)
restricted to good rows and columns. Indeed when $F$ is
colored, the active miss $E$ has extension color 1 on
$Y-y+x$. For $t\in Y-y$, either $E-y+t=C-x+t$ is colored
1 or it is missed like $E-y+x=C$. This proves persistence
on $F$ by the exterior pair rule at $E$. If $E-z+j$ or
$E-z+k$ were missed for $z\in X-x$, then $E-z+x=C-z+y$
would have to be colored and persistence on this colored
site at $(z,y)$ gives a contradiction on removing $x$.

If neither site is colored, both are inactive. Indeed their
blank pair $jk$ has different extension colors available at
$j,k$ on each side. They form an aligned edge via the two
witnesses $y,x$, since $E+x=C+y$ and $F+y=D+x$ have color 1.

A rectangle with rows $x,z$ and columns $y,w$ gives the two
sites
$$
               C-x-z+y+w,\qquad D-y-w+x+z .
$$
We can restrict either of these to color 1, with a miss
allowed, as soon as we have the two opposite witnesses.
For example from cell $(x,y)$ we restrict the second using
$E-z+j,E-z+k$. A selected cell therefore restricts both
sites. At a cell with two misses use the good points of
the new aligned edge.

We will apply this argument to several aligned edges using
the same ordinary row and column sets $X,Y$. At each cell,
selection agrees for all edges of a connected group of such
pairs. Indeed on sharing one of the exchanged sites, that site
is colored or active for a selected pair and inactive for an
unselected pair. In particular when all are unselected, the
exchanged sites give the same group of edges on inactive
misses.

## One side with five good points

If both sides have five good points, use the
[112 bound](Witnessed-Exchanges.md#at-least-ninety-six-misses).
So suppose that $C=X+r$, with $|X|=4$ and $r$ repeating the
color of $k$. We have the aligned pairs
$$
             X+r,\ D\quad\text{and}\quad X+k,\ D
$$
with tips $j,k$ and $j,r$ respectively. If $D$ has just four
good points for either pair, go to the next section with that
pair. Here take $Y=D$, with all five points good for both.

The three initial misses and the twenty cells already give at
least 27 misses. Each cell gives at least one. In every row
some $D-y+x$ is colored by coverage of $D+x$, so both
opposite sites in that cell are missed.

At each of the 60 rectangles there is one site obtained from
$D$ and two from $X+r,X+k$. They are new and distinct by
their counts on $X,Y$ and their remaining point. The site
obtained from $D$ is restricted to color 1. Indeed at any
unselected cell the two exchanged partners of $D-y+x$ differ
in just the last point $r,k$, so every row point still in
either partner is good.

Among the 120 sites obtained from $X+r,X+k$, at least 96
are restricted to color 1. Fix one of the two choices and one
pair of rows $x,z$. To have no restriction from any corner
of a rectangle, its two columns $y,w$ must be such that
$w$ is bad at $D-y+x$ in the exchanged pair at $(x,y)$
and conversely $y$ bad at $(x,w)$. Thus these pairs of
columns are disjoint, giving at most two exceptions per
choice and row pair. The total is at most $2\cdot6\cdot2=24$.

At most 60 of the 120 sites can use color 1. Indeed match the
two copies by taking complementary two-sets in $X$ and disjoint
two-sets in $Y$, which is possible since the bipartite graph
on the two copies of the two-sets in $Y$ is regular of degree
three. This matches disjoint sites. If $c$ of the restricted
sites use 1, the rectangles thus give at least
$96-c+c/2\ge66$ misses. The last term counts the opposite
sites from $D$, each used at most twice. This gives at least
$27+66=93$.

## Two sides with four good points

Now
$$
       C=X+r,\qquad D=Y+t,\qquad |X|=|Y|=4 ,
$$
with $X,Y$ good. Again $r$ repeats $k$, so $P=X+k$ is
the other partner of $D$. There is also the other partner
$Q$ of $C$. In what follows, an array with base $X+p$ has
sites
$$
           X+p,\quad X-x+y+p,\quad X-x-z+y+w+p
$$
at the base, cells and rectangles respectively. Similarly
for bases $Y+q$. The bases and cells are
all distinct, by their counts on $X,Y$ and the remaining
point. For rectangles, $X+p$ and $Y+p$ give the same sites
with the two chosen pairs complemented within $X,Y$.
We use the same notation for a base and its array, adding
a cell or rectangle index when needed.

### Different repeated colors

If $t$ repeats $j$ then $Q=Y+j$. The four bases form the
complete bipartite graph of aligned pairs. To see this,
$P,D$ is aligned with tips $j,r$ and $t$ is bad in $D$
since $D-t+j=Q$. By the repetition rule its other partner
$Q$ at $P$ gives an aligned edge with tips $t,r$. Indeed
$D-t+r$ cannot be a second additional inactive partner
of $P$. The edge $C,Q$ is already aligned by repetition at
$D$ in the original pair. All ordinary points $X,Y$ are
good throughout, since each endpoint has two partners that
differ in their last point.

Thus each cell gives at least two misses. On a rectangle all
four sites are restricted to color 1. For a selected cell this
is persistence. At an unselected cell the complete bipartite
graph persists and both differing tips are the unique bad
points in their respective sets, so every ordinary row and
column left is good. This gives at least $4+2(16+36)=108$.

### The same repeated color

Now $t$ repeats $k$, so $Q=Y+k$. The additional aligned edges
are $P,D$ and $C,Q$ with tips $j,r$ and $j,t$. The sites
$Y+r$ and $X+t$ are disjoint, so suppose $Y+r$ does not have
color 3, by interchanging the sides if necessary.

In the pair $P,D$, the point $t$ in $D$ is bad since
$D-t+r=Y+r$ does not have color 3. The repetition rule gives
an additional inactive partner of $P$, either $Y+j$ or $Y+r$.
The first is impossible since it would give $C$ a third
partner besides $D,Q$. Thus
$$
                         R=Y+r
$$
is a fifth inactive miss, and $P,R$ is aligned with tips $j,t$.
The pairs $C,D$ and $P,D$ have good points $X,Y$. The pairs
$C,Q$ and $P,R$ have all $Y$ good since $Q,R$ each have one
bad point in the last position. In $X$ denote their possible
bad points by the sets $B_Q,B_R$, each of size at most one.

The two arrays $C,P$ give the following further misses:
$$
        X-x+r+t\quad(x\in B_Q),\qquad
        X-x+k+t\quad(x\in B_R).                                \tag{1}
$$
Indeed $C-x+j$ and $P-x+j$ already have color 2, so any bad
point must fail on replacing it by $t$. These misses have
two of the four points outside $X,Y$, so are separate from
the arrays.

#### The rectangles give fifty-four misses

For every rectangle the sites from $C,P,D$ are restricted to
color 1. To check the one from $D$, take any cell on this
rectangle. If unselected in the first two pairs, the exchanged
partners from $C,P$ differ by only the tip, so the other
row point remains good. If selected, use persistence.

For the site from $C$, take a row $x$ of this rectangle
outside $B_Q$ and either column $y$. Then all three pairs
$P,D$, $C,D$, $C,Q$ participate in this cell. For selection,
persistence on $C,D$ suffices. Otherwise the exchanged site
from $C$ has two inactive partners from $D,Q$ differing by
the tip $t,k$. The other column point in the exchanged site
from $D$ is therefore good. This restricts the site from $C$
as claimed. Use a row outside $B_R$ for the site from $P$.

Pair each rectangle with the one using the complementary pairs
in $X,Y$. For each such pair the two sets of four ordinary
points are complementary in $X\cup Y$. Each is extended by
each of $r,k,t$, and we have just restricted all six sites
to color 1. They can be matched into three disjoint pairs by
a cyclic permutation of the last point across the two sides.
So the rectangles give at least $3\cdot18=54$ misses, counting
only these three arrays.

#### The remaining cells

In a cell on row $x$, both $C,D$ and $P,D$ participate,
giving at least one miss. If $x$ is outside $B_Q$ we have
the disjoint choices of pairs $C,Q$ and $P,D$, giving two
misses. If $x$ is outside $B_R$ use $P,R$ and $C,D$.
Unless $B_Q=B_R=\{x_0\}$ this gives at least $5+54+32=91$.

In this last case we have $5+54+28+2=89$, including (1).
Suppose the four cells in row $x_0$ contribute just one each.
The one miss must then be the site from $D$, to meet both
pairs. Hence the only possible color on $D+x_0$ is at
$Y+x_0$, and this must have color 1 since $x_0$ is good
in $C$ for $C,D$.

Let $G=X-x_0+r+t$ from (1). Apply the repetition rule to
$C,Q$ at $x_0$. This gives $G$ as an inactive partner of
$Q$ with tips $j,x_0$, since $C-x_0+j$ is colored. Thus
$Q-k+j=Y+j$ must be missed. Otherwise both replacements
at $k$ in $Q$ would be colored, forcing $Q-k+x_0=Y+x_0$
to have color 3.

But $Y+j$ is disjoint from $C$, which already has two inactive
partners. Hence $Y+j$ is active. It is also disjoint from $G$
with unused points $k,x_0$, so its two extensions by those
points have the same color. The extension by $k$ shows 2
from $Y-y+j+k$ for $y\in Y$, by repetition at $t$ in $D$
for $C,D$. The extension by $x_0$ shows 1 from $Y+x_0$.
This contradiction supplies the last miss.
