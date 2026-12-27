# Charging triangles in the ordinary graph

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 34 cannot be a first failure of the rank-five residue-four
formula. The [single-demand prices](five.md#single-demand-certificates)
and [four-mark theorem](four-marks.md#theorem) leave sixteen
profiles. For $d=W-z=0,1,2,3$ the support $z$ ranges from five
through $10,9,7,6$ respectively. The argument uses the
[unit-layer bound](thirtysix.md#combining-the-prices) and the
[restrictions on copies](thirtyfive.md#the-cases).

The new step counts independent five-sets with a charge for
triangles. The class restrictions bound the triangles twice,
first at their repeated color and then at the edge closing a
two-edge path. Run `leancap-run python3 -B thirtyfour.py`.
The [38 rows](thirtyfour.txt) have least margin $360811672$ at
scale $10^6$, at six unit marks in case 6 with at most 46
ordinary edges.

## Which colors can close a triangle?

Let $G$ be the graph on the $m=n-z$ ordinary points whose edges
are transversal pairs of the maximal classes, in a
[minimum-mass first failure](heavy.md#theorem). The following
arguments work at any $n\ge15$.

* **No ordinary edge repeats.** Otherwise delete both endpoints
  and the two colors. Neither has members left and the budget
  decreases by two, contradicting minimality of the order.
  In particular a repeated exception at an ordinary Hilton–Milner
  center must be pure. An exception containing an ordinary
  point forces all copies to have the same center by
  [palette equality](thirtyfive.md#copies-of-one-exception),
  and would then repeat an edge.
* **Every triangle has a repeated color.** Otherwise delete
  its three vertices and three colors in the same way.
  A monochromatic triangle requires a triangle class. Every
  other triangle uses two edges of one star, a wedge, and an
  edge of a different color closing that wedge.

For a class with $e$ ordinary edges use the wedge count $\binom e2$
on a star and count one on an all-ordinary triangle class, zero
on other triangle classes. Give **zero** to a Hilton–Milner star
with five ordinary leaves. Its exception is tight with demand one
and the star already pays there. An edge among the leaves would
give another payment.

There is a second bound on wedges of Hilton–Milner stars.
Suppose the ordinary edge $yz$ closes such a wedge at $x$ with
exception $E$, so $y,z\in E$. The closing color cannot itself
be Hilton–Milner. Indeed its center, say $y$, would lie in $E$
and its exception would meet $E$ at $z$, contrary to
[the two-center argument](thirtyfive.md#four-distinct-intersecting-exceptions).
Each closing edge pays for at most four wedges. The corresponding
exceptions all contain $y,z$, cannot repeat and are pairwise
intersecting.

If the closing color has a star of four transversal pairs,
say centered at $y$, it pays at $E$ and hence at $E-y+x$ by
[palette equality](thirtyfive.md#four-distinct-intersecting-exceptions).
The latter set must contain all four leaves. None is $x$, as
$xy$ already belongs to the wedge color. Thus the leaves are
exactly $E-y$. There is at most one possible exception, and
none if all leaves are ordinary.

Write $A$ for the sum of the wedge counts for Hilton–Milner
stars, $B$ for the sum over the other classes including triangle
classes, and $C$ for the number of ordinary edges in these other
classes with coefficients as follows.

* Use four per edge with fewer than four transversal pairs,
  including triangle classes.
* Use one per edge with four transversal pairs and a marked leaf,
  zero if all leaves are ordinary.

The number $T$ of triangles in $G$ satisfies
$$
                         T\le B+\min(A,C).                      \tag{1}
$$
For prices $0\le c\le a$ we may therefore charge $aT$ by paying
$aB+(a-c)A+cC$ over the individual classes.

## A recursion on nonneighbors

For a simple graph on $m$ vertices write $I_j$ for its count
of independent $j$-sets and $E$ for its number of edges. At each
vertex $i$ of degree $d_i$ take $G_i$ induced by the other
vertices outside its neighborhood. Then
$$
\begin{aligned}
 \sum_i I_{j-1}(G_i)&=j I_j,\\
 \sum_i E(G_i)&=mE-\sum_i d_i^2+3T,\\
 \sum_i T(G_i)&\le (m-3)T .
\end{aligned}
$$
For the second identity, an edge $uv$ occurs $m-d_u-d_v$ times
plus the number of common neighbors. Summing the latter counts
each triangle three times. This is the
[ordinary nonneighbor calculation](crossing-degree.md#a-degree-bound-for-independent-four-sets)
with the common-neighbor term kept exactly.

Let $R_{j-1}(M,x,y)$ be any lower bound on
$I_{j-1}+x E+y T$ on $M$ vertices. For $x,y\ge0$,
$$
 j I_j+(3x+(m-3)y)T\ \ge\
 \sum_i \left[R_{j-1}(m-1-d_i,x,y)+x d_i^2-mx d_i/2\right].    \tag{2}
$$
This allows a degree penalty and an edge price at the outer
level even though we have no control on their values inside the
smaller graphs.

For $j=3,4$ let $P_j(M,x)$ be the minimum of $I_j+xE$ by
[balanced clique partitions](five.md#single-demand-certificates).
On $M$ vertices the identity
$$
 I_3+T=\binom M3-(M-2)E+\sum_i\binom{d_i}2
$$
follows by inclusion-exclusion. Hence a lower bound on
$I_3+xE+T$ is
$$
 Q(M,x)=\binom M3+M\min_{0\le d<M}
 \left[\binom d2+(x-M+2)d/2\right]
$$
with zero for $M=0$. For $0\le y\le1$ use
$R_3(M,x,y)=(1-y)P_3(M,x)+yQ(M,x)$.

To bound $I_4+uE+vT$ start with $P_4(m,u)$. For $m\ge5$
also try $x=t/4$, $0\le t\le4(m-2)$ integral with $3x\le4v$,
and $y=\min(1,(4v-3x)/(m-3))$. By (2) each gives the bound
$$
 \frac m4\min_{0\le d<m}
 \left[R_3(m-1-d,x,y)+xd^2+(4u-mx)d/2\right].
$$
Use the floor of the largest bound as $R_4(m,u,v)$.

## Replay

Use the [order-35 row format](thirtyfive.md#replay) through
the case-5 discount, with $Y_0=0$. In case 0 allow the majority
discount on primary copies and permit arbitrarily many further
pure copies without discounts for their number. Omit all
nonprimary copies of nonpure exceptions, impossible by simplicity.
The same graph now counts every ordinary edge exactly once.

Append $a,c$ from (1), then triples $u,v,w$ of nonnegative
integers. Require $\sum w=S=10^6$ and
$\sum w(3u+(m-3)v)\le5a$. Write $P$ for the edge price and
$H$ for the shortfall price per selected unit mark. With
$D=\sum_i(4-d_i)_+$, the required graph contribution
$S I_5+P E-(z-d)H D+a T$ is at least
$$
 \frac m{10}\min_{0\le k<m}\left[
   \sum_{u,v,w} w\left(2R_4(m-1-k,u,v)+uk(2k-m)\right)
   +5Pk-10(z-d)H(4-k)_+
 \right]
$$
by (2). The [integer routines](triangle_prices.py) round this
down. The [row checker](thirtyfour.py) compares the full
required total against $b$ times the largest individual bill
with the triangle charges included. It checks every case on
consecutive intervals covering zero through $5b$ ordinary edges.

A [separate regression](check_triangle_prices.py) counts independent
sets and triangles directly on all 33,867 labelled simple graphs
of orders one through six and 114 sampled graphs on the actual
ordinary grounds. Run `leancap-run python3 -B check_triangle_prices.py`.
