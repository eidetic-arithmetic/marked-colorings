# The first odd boundary is impossible at even witness distance

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The exact slice](One-Bit-Slice.md#the-exact-slice) ·
[The two thresholds](Opposite-Slices.md#two-distances)

## Result

Keep the [hypothetical marked saving](Opposite-Slices.md#two-distances)
and let $r$ be the least distance at which the excess over the
sum of the moving point weights reaches three. Then
$$
                    r\ \text{even}\quad\Longrightarrow\quad n\ge2r+2.
$$
Indeed [strict localization](Strict-Half.md#strict-localization)
gives $n\ge2r+1$. At equality write $r=2p$, $t=r+1=2p+1$.
We may assume $p\ge4$. The smaller possibilities $r=4,6$
are excluded by the [nine-path bound](Nine-Routes.md#theorem)
and the [one-change theorem at thirteen](Thirteen-Signs.md)
via the [path criterion](Cut-Paths.md#relation-to-instability-in-consensus).

Use the notation of [the exact slice](One-Bit-Slice.md#the-exact-slice).
We vary the **internal** choice $C$ over all $p$-sets in
each of $I,J$. The **exterior** choice $\beta$ is obtained from
$K$ by removing $p$ points and adding $p$ points of $V$.
These are two products of Johnson graphs. Write $Z=C\beta$.

The first ball of [the two comparisons](One-Bit-Slice.md#the-two-neighboring-balls)
has radius $p-1$. Even preserving any one point of $I\cup J$
it reaches first and last neighbors of the original interval,
where $m$ is zero and one. Thus all internal point lists at
$Z$ are exact and
$$
            |g(Z)|=2sp+a(Z),\qquad a(Z)\in\{0,1\}.             \tag{1}
$$
Call $a=0$ an exception, and retain the bit $b(Z)$ on $M$.
At every exception the other comparison gives
$$
 m(\bar D)=1-b(Z)\qquad
    \text{for every proper } D\text{ at }d(C,D)\le p-2 .        \tag{2}
$$

## An exception forces one specific name

Recall the two names $L,R$ from
[signed rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates).
Both are present at $X=IK$ and absent at $Y=JK$.
On proper $DK$ only $R$ of the two is present. The word $g$
normalizes the reading at every proper $DK$ to zero. Thus
the only one in $g(X)$ is at $L$, and the only one in $g(Y)$
is at $R$.

We claim
$$
  a(Z)=0,\ b(Z)=1\ \Longrightarrow\ g_L(Z)=1,\qquad
  a(Z)=0,\ b(Z)=0\ \Longrightarrow\ g_R(Z)=1.                  \tag{3}
$$

Take $a(Z)=0,b(Z)=1$ and choose a first internal neighbor
$D=I-i+j$ on a shortest path from $I$ to $C$. Then $D$ and $C$
have distance $p-1$ and $m(\bar D)=1$. The distance from $Z$ to
$DV$ is $(p-1)+(p+1)=r$. On the lists the cost is exact, the
$M$ bits differ, and $g(DV)$ is all ones. Thus the excess is
$1+(2-a(Z))=3$. We have a **new shortest three-unit interval**,
with $DV$ low and $Z$ high.

Consider its last steps, viewed from $DV$ toward $Z$, exchanging
a point of $D\setminus C$ for one of $C\setminus D$. They move
from internal rank one to rank two. They change the natural lists
at those two points and must also toggle $M$, since $g$ is fixed
on all proper choices at $V$ and every last step is full.
At least two departures and two arrivals are available here.
Hence $M$ is the common extra name of the last steps in the
[new full-list formulas](Signed-Intervals.md#rigidity-on-all-proper-intermediates).
Indeed it is the only name common to these last steps.

The corresponding first steps from $Z$ use exactly the same
two natural lists and **lose** one new extra name in place
of $M$. That extra name is outside all the original internal
lists. The only such lists that differ at the new endpoints
belong to the two sets of internal moving points, and each
has just been accounted for in their last steps. The extra
name is absent at $DV$, so it cannot be $L$, which is present
there. Its normalized value goes from zero to one since
$g(DV)$ is all ones.

Take any of these first steps to $Z'$. Its internal rank is
$p-1$, $b(Z')=1$ and $|g(Z')|=2sp+1$, with the $L$ entry
unchanged. Comparing with $X$ at distance $r-1$ gives
$$
                   3-2g_L(Z)=E(X,Z')\le2.
$$
This proves the first implication. Apply it to the interval
$Y^c,X^c$ and $Z^c$ to get the second. This exchanges $K,V$
and $L,R$, complements $b$ and preserves the normalized word.

## Keeping a connected internal family

We may restrict to a nonempty connected family $\mathcal C$
of central choices $C$, closed under internal complementation,
on which **all exceptions have the same bit** for every exterior
choice. If there are no exceptions or only one bit occurs, use
the whole product.

Otherwise fix $C_0$ at which some exception has bit zero.
A choice $C$ admitting a bit-one exception must have
$d(C,C_0)\ge2p-3$. Indeed at distance at most $2p-4$ the
two balls in (2) share a vertex on a shortest path within
the central product. They prescribe opposite values there.
In each of the two halves retain choices whose distance to
the corresponding half of $C_0$ is $\lfloor p/2\rfloor$ or
$\lceil p/2\rceil$. This product is connected, being formed
in each factor by one or two consecutive Johnson ranks, and
is closed under complementation. All its distances from
$C_0$ are at most $2\lceil p/2\rceil<2p-3$ for $p\ge4$.
No bit-one exception remains.

## More than half the exterior choices are regular

Call $\beta$ regular if $a(C\beta)=1$ for every $C\in\mathcal C$.
Index it by the two $p$-sets removed and added. Two nonregular
choices cannot be disjoint in both halves. Otherwise take
exceptions $C\beta,D\gamma$. Their $b$ values agree and by
(3) their two words share an entry. The distance of the words
is at most $4sp-2$, two below the baseline for exterior
distance $2p$. The internal lists have exact cost. This
contradicts [nonnegative excess at distance at least three](One-Bit-Slice.md#the-exact-slice).

Thus the proportion of regular choices is at least
$$
                            \frac{p+1}{2p+1}.                    \tag{4}
$$
Take a random cyclic order of $K$ and a random bijection
to $V$. Use the $2p+1$ consecutive $p$-sets and their
images under this bijection. Moving the start by $p$ steps
cycles through all of them with consecutive choices disjoint
in both halves. At most $p$ of them can be nonregular.
Average over the two random choices.

## A three-step path and a common center

Use the following graph fact in the product of two copies
of $J(2p+1,p)$, $p\ge4$. Any induced subgraph of density
at least (4) contains

* a vertex $v$ with three neighbors $x,y,z$ reached by
  exchanges on pairwise disjoint points, and
* after naming the three suitably, a shortest path
  $x,v,w,u$ of length three in the ambient product,
  all in the subgraph.

Indeed the full degree is $B=2p(p+1)$ and all adjacency
eigenvalues are at least $-2p$. In one half the adjacency
matrix plus $p$ times the identity is the Gram matrix of the
incidences with $(p-1)$-subsets. The product adds the two
operators. Subtracting the mean from the indicator of the
subgraph, its average internal degree is therefore at least
$$
       (B+2p)\frac{p+1}{2p+1}-2p
           =\frac{2p(p^2+p+1)}{2p+1}>4p.
$$

There is an internal edge $vw$ with degrees strictly above
$2(p+1)$ at $v$ and $4p$ at $w$. Otherwise all neighbors
of the vertices above $4p$ lie among the vertices at or
below $2(p+1)$. If the two classes have sizes $h,l$, the
sum of the degrees of the first is at most
$\min(Bh,2(p+1)l)$. Including the second class gives total
at most $4p(h+l)$, by splitting at $l=ph$. This contradicts
the average degree bound.

The exchanges at $v$ form a bipartite graph of maximum
degree $p+1$, with the two halves on disjoint grounds.
With more than $2(p+1)$ edges it has a matching of size
three by König's theorem. At least one of its edges, giving
$x$, avoids both points of the step to $w$. At $w$, all
exchanges meeting any of the four used points number at
most $4p$. For each used pair, its two points are on
opposite sides of the exchange graph in their half, costing
at most $p+(p+1)-1$ edges. A fresh step to $u$ now gives
the required path.

## Two distances for the remaining bit

At a regular $\beta$ adjacent choices in $\mathcal C$ spend
$2s$ changes on internal lists. The words $g(C\beta)$ have
constant weight and differ by at most one, so are equal.
Write $g_\beta$ for this word. Along any edge between
regular exterior choices it changes in at most $2s$ places,
again by parity. Put $b_\beta(C)=b(C\beta)$.

Suppose regular choices $\beta,\gamma$ are joined by a
shortest path of length $k$ through regular choices.
Whenever $C,D\in\mathcal C$ and $d(C,D)+k\ge r+2$, we have
$$
                          b_\beta(C)\ne b_\gamma(D).
$$
Indeed $g_\beta,g_\gamma$ differ in at most $2sk$ places
and the internal lists have exact cost. Equal bits would
give nonpositive excess, hence excess at least three on
complementing one endpoint at distance at most $r-1$.

For $k=2$ this makes $b_\beta(C)$ opposite to
$b_\gamma(\bar C)$ everywhere. For $k=3$ it also forces
both functions constant, since two adjacent internal
choices are both at distance at least $r-1$ from the
complement of the first.

Apply the graph fact to the regular choices. The path
$x,v,w,u$ makes $b_x$ constant. The two-step paths
through $v$ from $x$ to $y$ and to $z$ make $b_y,b_z$
equal constants opposite to $b_x$. But the path from
$y$ to $z$ through $v$ is also a shortest two-step
path. This contradiction proves the result.
