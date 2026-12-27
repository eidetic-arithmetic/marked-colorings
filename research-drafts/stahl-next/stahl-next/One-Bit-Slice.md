# One bit left at the first odd boundary

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Two excess thresholds](Opposite-Slices.md#two-distances) ·
[Signed interval rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates)

## The exact slice

Use the actual saving and the distances $r,q$ of
[the two-threshold theorem](Opposite-Slices.md#two-distances).
Suppose
$$
                              n=2r+1.
$$
Then $q\in\{n-2,n-1\}$, since $r+1\le q$ and $q\le2r-2$
would give $r+q<n$. In particular, by complementation,
$$
   E\ge0\quad(d\ge3),\qquad
   0\le E\le3\quad(3\le d\le n-3).                            \tag{1}
$$

Take any shortest three-unit interval $X,Y$. Write
$I=X\setminus Y$, $J=Y\setminus X$, $K=X\cap Y$,
$V=(X\cup Y)^c$ and $t=r+1=|K|=|V|$. Use $C$ for an
$r$-set of $I\cup J$ and $\bar C$ for its complement there.
Call $C$ proper if $1\le p=|C\cap J|\le r-1$. Use $CK$ for
$C\cup K$, and similarly for other disjoint unions.

All common lists have size $s$ by the
[two-threshold theorem](Opposite-Slices.md#two-distances).
Orient $X,Y$ to have offsets one and zero. On **every**
proper $CK$ the palettes consist of

* the natural membership readings on $s$ names per point
  in $I\cup J$,
* one bit $m(C)$ on the name $M$, equal to the offset, and
* a constant reading on the remaining $2st+2$ names.

In particular $m=0$ at $p=1$ and $m=1$ at $p=r-1$.

Indeed [signed rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates)
leaves only a possible error on one name of some $B_j$.
For an erroneous presence $j\notin C$ and $M$ is absent.
The first exchange $X-i+j$ with $i\in I\cap C$ has all lists
correct and $M$ absent. Its distance from $CK$ is $p+1\ge3$,
since first exchanges are correct. The error costs one change
compared with the baseline on this pair, contradicting (1).
For an erroneous absence use $Y-j+i$ with $i\in I\setminus C$.
Both have $M$ present and the distance is $r-p+1\ge3$.
This proves the description.

## The two neighboring balls

For an exterior $t$-set $\beta\subset K\cup V$ put
$e=d(K,\beta)$. For $Z=C\beta$ write $b(Z)$ for its $M$ bit,
$w(Z)$ for its number of wrong list entries and $g(Z)$ for
the remaining $2st+2$ readings, normalized by flipping each
bit with constant value one on the proper $CK$. Put
$$
                      a(Z)=|g(Z)|-2se .
$$
The readings at $DK$ for proper $D$ have no errors, bit $m(D)$
and remaining word zero. At $DV$ they have no errors, bit
$1-m(\bar D)$ and remaining word all ones, by complementation.

Fix $2\le e\le t-2$. Let $h_Z(D)$ count the wrong entries at
$Z$ whose point changes membership from $C$ to $D$. Comparison
to $DK$ and to $DV$ at distances less than $r$ gives respectively
$$
 \begin{aligned}
   a+w-2h_Z(D)+|b-m(D)|&\le2
       &&(d(C,D)\le r-1-e),\\
   2-a+w-2h_Z(D)+|b-1+m(\bar D)|&\le2
       &&(d(C,D)\le e-2).
 \end{aligned}                                                  \tag{2}
$$
Here and below the internal choices in balls are proper.
These inequalities follow by adding the list cost
$2s d(C,D)+w-2h_Z(D)$ to the two other costs.

Taking $D=C$ gives $0\le a\le2$ and $w\le1$.
If $a=2$ the first ball is monochromatic for $m$.
If $a=0$ the second ball is monochromatic for $D\mapsto m(\bar D)$.
An error requires
$$
             w=1,\quad a=1,\quad b=m(C)=1-m(\bar C).
$$
Moreover both balls are monochromatic in the indicated
readings after fixing the membership of the one erroneous
point to its value at $C$.

## No connected family with two mixed neighborhoods

Take $r\ge7$ and $2\le e\le t-4$. Consider the
proper $C$ satisfying both of the following tests.

1. The first ball in (2) takes both $m$ values and the second
   takes both $m(\bar D)$ values.
2. For each point of $I\cup J$, at least one of these two
   balls still takes both of its indicated values when that
   point has the same membership as at $C$.

**No connected nonempty family of such choices is closed
under $C\mapsto\bar C$.** In particular a bit depending only
on the internal rank, with a transition near the middle, faces
an obstruction even though it has complete freedom on many
other ranks. Here is the proof.

Suppose there is such a family $\mathcal C$. On it $w=0$
and $a=1$ by (2). At fixed $\beta$ two neighboring internal
choices spend $2s$ changes on lists. Their remaining words
$g$ have the same weight and differ in at most one place,
so are identical. Write this common word as $g_\beta$.
At fixed $C$, adjacent exterior choices in the same rank
give words $g_\beta$ at distance at most $2s$, again by parity.

Choose three exterior choices in this rank at pairwise distance
three. In the $e$ points removed from $K$ use $e-2$ fixed
points and three disjoint options for the remaining two.
In the $e$ points added from $V$ use $e-1$ fixed points and
three options for the last point. This works since $t-e\ge4$.
Any two choices can be joined by three exchanges in this rank.

At a fixed $C_0$ two choices $\beta,\gamma$ have the same
$b$ reading. There exist $C,D\in\mathcal C$ with
$$
                 d(C,D)\ge r-1,\qquad b(C\beta)=b(D\gamma).
$$
Otherwise the two functions are opposite after complementing
the internal choice. They are constant on adjacent internal
choices, since any two such choices are both at distance at
least $r-1$ from the complement of the first. This contradicts
their agreement at $C_0$.

Now $C\beta,D\gamma$ are at distance at least $r+2$.
The lists account for $2s d(C,D)$ changes, the $b$ readings
agree and $D(g_\beta,g_\gamma)\le6s$. Thus the excess is
nonpositive. Complementing one endpoint gives at least three
units of excess at distance at most $r-1$, impossible.

For instance, take $e=3$ and suppose $m$ depends only on $p$ and changes
between $\lfloor r/2\rfloor$ and $\lfloor r/2\rfloor+1$.
Use all choices with $p=\lfloor r/2\rfloor$ or
$\lceil r/2\rceil$. This connected family is closed under
complementation. Both radii in (2) are at least one. The
two ranks on opposite sides of the change are reached within
one step from each of these choices and their complements,
even preserving any one given point. Hence both tests hold,
a contradiction.

## A complementary pair must agree in every central cube with square centers

For $r\ge7$ use the band
$$
                        3\le |C\cap J|\le r-3 .
$$
At $e=3$ the radius of the first ball in (2) is $r-4$.
For **every** $C$ in the band this ball contains both a
first and a last neighbor of the original interval, even
after fixing the membership of any one point. Indeed one
can return to rank one in $p-1$ steps keeping the prescribed
point unchanged. In choosing the single arrived point and
the single departed point, retain the prescribed change if
it is one of them. The same argument goes to rank $r-1$.
Thus the first ball satisfies the entire first-side requirement
of both tests. The second radius is one.

Consequently in this band the vertices with an opposite-color
neighbor under $m$ **cannot contain a connected family closed
under complementation**. Otherwise complement that family,
and every second ball on the new family takes both $m(\bar D)$
values. The preceding theorem gives a contradiction.

Here is a useful concrete consequence. Pair the points of
$I$ among themselves and those of $J$ among themselves,
with one mixed pair if $r$ is odd. Choose one point of each
pair, giving an $r$-cube. For each square add one of its two
other common Johnson neighbors made by taking one whole
free pair and neither point of the other. Choose this center
in the band and use complementary centers on opposite squares.
This is possible. At even $r$ the cube has rank $r/2$ and
centers change the rank by at most one. At odd $r$ with
the mixed pair fixed, the two candidate ranks average the
rank of the square, already one of the two central ranks,
and differ by at most two. If the mixed pair is free, the
two choices have the two central ranks.

**Among the cube vertices and the chosen square centers
there exist $C,\bar C$ with $m(C)=m(\bar C)$.** To prove it
use an abstract graph containing the cube edges and joining
each new center to the four vertices of its square. Give
distinct squares separate center vertices even if their
Johnson readings agree. Every closed walk reduces by
triangles and reversals. First replace a visit to a center
by a path on the square using the attached triangles.
Then commute successive distinct cube directions, using the
triangles around a square, until all steps cancel in pairs.

If $m$ were antipodal on this graph, the
[component tree](Local-Deficit.md#the-component-tree)
would have a central edge exchanged end for end. Removing
that edge partitions the original graph into two connected
sides exchanged by complementation. Every edge of the cut
joins opposite colors. All the cut edges are connected by
successive triangles containing two cut edges. Indeed any
two cut edges complete to a closed walk using paths within
the two sides. In a triangle reduction of this walk the
parity of the number of edges from each triangle-connected
class of cut edges is invariant, so the two belong to the
same class. Their endpoints therefore give a connected
complementary family of vertices having opposite-color
neighbors. Passing to the Johnson readings preserves these
properties, a contradiction.

Each agreeing pair supplies **two parallel exterior intervals
of excess three at distance $r+1$**. Indeed $CK,\bar C K$
differ in just the $2sr$ list entries. Complementing one
of the two vertices gives the claim in either order.
