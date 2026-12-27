# Saturated four-sets and low ordinary degrees

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 36 cannot be a first failure of the rank-five residue-four
formula. The [previous prices](five.md#single-demand-certificates)
and [four-mark theorem](four-marks.md#theorem) leave eleven profiles
here. With $z$ positive marks and $d=W-z$ further units their ranges
are $5\le z\le9,8,6$ for $d=0,1,2$ respectively.

The key is to count [saturated four-sets](star-prices.md#saturated-sites-on-one-unit-layer)
and independent five-sets **on the same graph**. A color wastes
many more payments if its ordinary edges touch the neighbors of
a mark. To avoid this cost the graph needs low degrees. We price
the shortfalls below degree four inside the cloning argument.

Run `leancap-run python3 -B thirtysix.py` for the 32 integer
comparisons in [thirtysix.txt](thirtysix.txt). The smallest
margin is $232440626$ at scale $10^6$, with six units on six
points and 60 through 64 ordinary edges.

## The two layers

Take a [minimum-mass first failure](heavy.md#theorem) and enlarge
all $b=n-9+W$ classes to maximality. Use their graphs of
transversal pairs. An edge forces every extension in its color.
On the $m=n-z$ ordinary points let $G$ be the multigraph of all
ordinary edges, with one copy per color, $E$ its edge count, and
$I$ its number of independent five-sets. Put
$$
 B(G)=\sum_v(4-\deg_G v)_+ .
$$
For nonnegative $a,P,H$ the minimum of
$$
                       a I+P E-H B(G)                         \tag{1}
$$
occurs on a disjoint union of cliques. Repeated edges can be
removed. Among minimizers maximize the sum of squared sizes of
true twin classes (vertices with equal closed neighborhoods).
For adjacent distinct classes redistribute their combined size
between the two types. The union is a clique. Both $I$ and $E$
are affine in this split. The degrees within each type are constant,
and all external degrees are affine. Thus $B$ is convex and the
minimum of (1) occurs at an endpoint, increasing the tie breaker.
This proves the claim. We enumerate **all** partitions.

Now fix one unit mark $y$ and consider sites consisting of $y$
and four ordinary points. In each color with a crossing edge at
$y$ take the group of its ordinary neighbors there. Write
$a_i$ for the positive group sizes, $c_j$ for the number of size
$j$ and $r=\sum a_i$. Each group met forces one payment, against
demand two. Use the [excess bound $V$](laminar.md#the-other-unit-layers)
for these payments and the [additional bound $w$ per ordinary edge](star-prices.md#saturated-sites-on-one-unit-layer)
in all colors without a group at $y$. A four-set meeting at least
two groups is called saturated.

Suppose $\ell\le E\le u$ and let $s$ count ordinary edges in
colors with a group at $y$. We have $s\le 4c_1+c_2$. At this mark
we can charge at least
$$
                         V+w(\ell-s)_+                        \tag{2}
$$
wasted payments. The next two steps improve (2) for $r\le m-6$
and at least two groups. Otherwise set both improvements to zero.

## A repeated neighbor

Put $a=\max a_i$ and let $a'$ be the second largest size. If
the groups overlap, add to (2) at least
$$
                      J=(r-a-a')\binom{m-r}2.
$$
Indeed [separate the groups](laminar.md#the-other-unit-layers)
one occurrence at a time, moving to an unused vertex without
increasing the excess. Immediately before the last move, exactly
two groups share a vertex. In the comparison of the old and new
positions take one point of any third group and two points still
unused after the move. On each such pair of four-sets the excess
falls by one. The final disjoint groups have excess exactly $V$.
The bound $w$ still applies to the original groups.

## Disjoint groups and individual endpoints

Suppose instead that the groups are disjoint. Let $U$ be their
union and put $w_0=e_2((a_i)_i)\ge w$, counting pairs from
different groups. In an ordinary edge graph of a color without
a group at $y$, call an edge touched if it meets $U$. Write
$d_0=r-a$. Define $M$ as the minimum of
$$
 \binom{m-3}2-\binom{m-3-(d_0-1)}2
$$
and, for $1\le h\le5$ and $A=m-7+h$,
$$
 \binom A2-\binom{A-d_0}2
        -\frac{(h-1)(A-h+1)}2-\frac23\binom{h-1}2 .
$$
For each untouched edge we count $w_0$ saturated four-sets.
For each touched edge we count at least $M$. These counts can
be added within the color.

For a star, give each untouched edge all four-sets extending it
by two points from different groups. These sets contain exactly
one untouched leaf. Now suppose there are $h$ touched edges.
For each of these avoid all untouched leaves. Besides the two
endpoints at least $m-2-(5-h)=A$ points remain. If the endpoints
do not already saturate the set, at least $d_0$ of these points
belong to other groups than the one met. Choose $A$ points
retaining $d_0$ such choices. If already saturated designate
any $d_0$ points. Count extensions by pairs meeting the designated
points. Give the edge weight $1/j$ on a set containing $j$ touched
leaves. At most $h-1$ other touched leaves are available, so
the loss from these weights is at most the two subtracted terms.
Indeed for $k$ other available leaves the penalty on all pairs
is $k(A-k)/2+2\binom k2/3$, increasing up to $h-1$. The weights
on any set sum to at most one.

For a triangle use the same count for untouched edges. For any
touched edge exclude the third vertex, retaining at least $d_0-1$
eligible points if another group is needed. This gives the first
bound in the minimum and no repetitions.

Put $\lambda=\max(0,\lfloor(M-w_0)/2\rfloor)$. If $\lambda=0$
keep (2). Otherwise each endpoint in $U$ earns the additional
$\lambda$ over the $w$ allowance. The total number of these
endpoints over the colors without a group is at least
$$
           \sum_{v\in U}\deg_G v-2s\ \ge\ 4r-B(G)-2s.
$$

## Combining the prices

Use prices $0\le Y_i\le S=10^6$ for each membership on a site
with $i$ marks, raising the price on independent ordinary
five-sets to $S$. In (2) write $Y=Y_1$. Fix a price $H\ge0$
per missing degree at one unit mark. For either configuration
of the groups, the price of the waste at this mark plus $H B(G)$
is at least
$$
 Y\big(V+w(\ell-s)_+\big)
 +\min\big(YJ,\ \min(H,Y\lambda)(4r-2s)_+\big).               \tag{3}
$$
For disjoint groups this uses
$(4r-B(G)-2s)_++B(G)\ge(4r-2s)_+$. For overlapping groups
use the first entry of the minimum.

Select $z-d$ distinct unit marks. Give each color a discount
$p_j$ for each group of size $j$ at a selected mark and add a
levy $L$ per ordinary edge of this color at each such mark
where it has a group. The maximum of
$$
                  \sum_j c_j p_j - Ls - (3)
$$
at one mark is bounded by `rebate`. For fixed group sizes test
the endpoints of $0\le s\le4c_1+c_2$ and the breakpoints $\ell,2r$
in this interval. Between consecutive tests the expression is
convex, since the minimum in (3) is concave there. Use
[the same truncation after $r>m$](laminar.md#the-other-unit-layers)
with $p_j\le Y L_{m+1}(j)$, where $L_N(j)=\binom{N-1}4-\binom{N-1-j}4$.
There are no additional terms from $w,J,\lambda$ in this tail.

Pay $P$ per ordinary edge in each class, and add
$(A_0-A_1)$ per edge for the bounds $\ell\le E\le u$.
Write $R$ for the rebate. Before the class count discounts below
the required total is at least
$$
\begin{aligned}
 &\sum_{i=0}^5 Y_i\left((1+i)\binom zi+d\binom{z-1}{i-1}\right)
                  \binom m{5-i} + A_0\ell-A_1u -(z-d)R\\
 &\quad+\min_G\big((S-Y_0)I+PE-(z-d)H B(G)\big).
\end{aligned}
$$
The first sum counts all demanded memberships, with the
$\binom{z-1}{i-1}$ term counting one extra unit wherever it
occurs. For the graph minimum use (1).

## Individual classes and count discounts

Use the [capacities](five.md#normalization-and-capacities) $T_t$
for a pair star with $t=0,\ldots,5$ leaves and the exact size of
a triangle. Record the number of marked leaves, or the number of
marked triangle vertices. Enumerate the forced extensions on
each layer by taking sets containing the center and subtracting
those avoiding all leaves, or taking at least two triangle
vertices. These are paid at $Y_i$. Allow $S$ for all remaining
members up to capacity. For a marked center with a marked leaf
the class meets the marks throughout, so $\max_{i\ge1}Y_i$
suffices. Single edges through one ordinary point can be listed
as stars at that point. A single edge joining marks can be listed
as a star at a mark.

A star centered at an ordinary point supplies one singleton
group at each marked leaf. A star at a mark supplies a group
of its ordinary leaves there if any. A triangle supplies the
same group of ordinary vertices at every marked vertex if
nonempty. In each case, of $g$ groups of common size $j$, charge
the levy at all $g$ and discount at least $(g-d)_+$ groups.

Apply these further restrictions.

* At a marked center five leaves must all be marked by
  [repair](repair.md#one-exception). With support five all
  marked centers have at most three leaves. At unit marks use
  [the four-set exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
  A heavier mark has at most one further point of at least its
  weight since $d\le2$. With four leaves there is an ordinary
  leaf if any such point lies outside the leaves and center.
  Thus [one-trace repair](repair.md#exceptions-through-a-common-trace)
  works even for the last survivor.
* Discount $F$ per five-leaf class and subtract $F(b-3)$ from
  demand by the [Hilton–Milner count](five.md#forcing-multiple-classes-outside-hiltonmilner).
  For $z=5$ subtract just $24F$. Otherwise 25 such classes with
  ordinary centers could be removed along with their centers,
  padding to 25 ordinary points as necessary. At eleven points
  the remaining $2+W$ classes cannot cover with just 25 losses
  by the [seventy-loss bound](large-thirteen.md#at-least-five-classes-of-size-at-most-405).
* Call a five-leaf class centered at an ordinary point with all
  its leaves marked pure. Its exception is tight. Otherwise
  deleting its center and the class would be a saving on a
  smaller ground. With five unit marks at most six pure classes
  can occur, since they share that one exception. Discount $K$
  for each, subtracting $6K$ from demand.
* With six unit marks split into two cases. In case 1 no
  five-leaf class has a marked center. In case 2 there is such
  a class. All six five-sets on the marks have identical palettes
  by [equal-weight repair](repair.md#one-exception). A pure
  class would serve just one, so none is permitted. The pure
  class discount has no cost here. Use case 0 elsewhere.

## Replay

Each row of [thirtysix.txt](thirtysix.txt) gives
$z,d,\text{case},\ell,u$, the six $Y_i$ starting at zero,
$P,H,L,F,K,A_0,A_1$ and five $p_j$ starting at one.
The prices were found by linear programming. The
[checker](thirtysix.py) verifies all signs, covers the full edge
range from zero through $5b$ in each case and compares the
required total to $b$ times the maximum adjusted class bill.
All comparisons are strict using integers alone.

For a separate check run `leancap-run python3 -B check_degree_prices.py`.
It [labels every graph vertex](check_degree_prices.py) and counts
the forced unions by inclusion-exclusion. This includes the single
edge joining two marks, needed even when the support has seven
points. The distinct descriptions number 33 at five marks, 38 in
each of the two special cases at six and 39 otherwise. Scanning
every integer $s$ also reproduces all 32 rebate maxima.
