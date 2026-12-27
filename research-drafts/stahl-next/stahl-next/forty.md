# Counting a second incidence on four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Forty points cannot be the **first** failure of the rank-five
residue-four price. The [earlier reductions](five.md#single-demand-certificates)
leave ten profiles here. The main step below handles one through four
unit marks, with at least 165 losses needed in the tightest case.
The argument works with maximal nonstar classes on the original
ground and does not require a lower price at 39 for the reduced
profiles.

The reusable point is a graph inequality for a demand of two. For
a four-set with no forced incidence we must buy two, and with exactly
one forced incidence we must buy one. The latter term is important
at this order. [Common neighborhoods](#the-second-incidence) turn
it into a linear combination of independent-set counts. We can then
[clone vertices in two stages](#two-stages-of-cloning), first respecting
a prescribed subset, then allowing its size to vary.

Run `python3 -B forty.py` for the integer checks and `python3 -B five.py`
for the complete list of sufficient tests.

## Reduction to unit marks

Write $z$ for support and $W$ for mass. By [the price file](prices.txt)
and the capacity checks in [five.py](five.py), it suffices to exclude
$W=z=1,\ldots,6$ and $W=z+1$ for $z=1,\ldots,4$.
There are $31+W$ families. Keep their original maximal enlargements.

Stop as soon as $W=z\le4$. Otherwise remove a pair star centered
at a mark if it has at least four leaves, requiring five leaves when
$W=6$. Consume a unit at the center. All exceptions contain all leaves
and avoid the center, costing at most 35 missing incidences for four
leaves and one for five. The profiles remain in the same list and
we stop with at least one mark. Thus at most $1+4\cdot35=141$
incidences need to be allowed.

If no removal is possible outside the stopping cases, apply
[the simultaneous crossing bound](five.md#several-simultaneous-unit-marks)
with these changes. At mass six allow up to four leaves at a marked
center. At a double mark charge waste above **three** forced incidences
on sets meeting only that mark. With $r\le m=40-z$ crossing occurrences,
balancing gives $\binom r4$ in place of the unit-mark expression.
Thereafter the linear continuation has slope $\binom{m-1}3$, since
all four-sets in the balanced distribution have at least four
occurrences. Use this rebate just once, with the usual rebates at
the other marks. The within-class correction is unchanged by the
1-Lipschitz property. The six price rows in `verify` all give margin
greater than 141.

## The graph bill

Now take $z$ unit marks, $1\le z\le4$, and $m=40-z$ ordinary
points. Call a membership forced if the set contains a transversal
pair of that class. Put price $p=2290$ on each occurrence of an
ordinary pair or crossing pair (one marked and one ordinary point).
Charge one per membership outside the forced part. By
[the class bounds](five.md#normalization-and-capacities) the total
per class is at most $11451$. Indeed the bounds on memberships
outside the forced part, in order of pair-star size zero through five,
are
$$11451,\ 8470,\ 4760,\ 2115,\ 530,\ 1.$$
A triangle has none.

Let $G$ be the simple graph of ordinary pairs with $E$ edges.
Use $I_j$ for independent $j$-set counts. All demand on independent
ordinary five-sets must be paid outside the forced part.

For one fixed mark put $d_v$ equal to the multiplicity of its
crossing pair to ordinary vertex $v$, and $R=\sum_v d_v$.
Let $A$ consist of the $t$ points with $d_v=0$.
For a four-set $S$ of ordinary points, the number of forced
memberships at its extension by the mark is at most the number of
ordinary edges in $S$ counted with multiplicity, plus $\sum_{v\in S}d_v$.
Thus for simple ordinary edges the required extra payment is at least
$$
 J_0+J_1,\qquad
 J_0=2I_4(G[A])+N_1(G[A]),
$$
where $N_1$ counts four-sets inducing exactly one edge, and $J_1$
counts independent four-sets with three points in $A$ and a fourth
of crossing multiplicity one. Each additional copy of an ordinary
edge can reduce this bound by at most $z\binom{m-2}2\le p$ across
all marks. Its price absorbs the reduction.

For each mark separately we prove
$$
 I_5(G)+pE+z(pR+J_1+J_0)\ge (31+z)11451+M_z,\qquad
 (M_1,M_2,M_3,M_4)=(165,1437,2123,1685). \tag{1}
$$
Average over the $z$ marks. The demands counted at the different
marks are on disjoint collections of sets. The resulting bill exceeds
the available one even after allowing the 141 losses.

## The second incidence

The following works on any graph on $t$ vertices. Write $a_j$ for
its independent-set counts. Always
$$
 J_0\ge 2\binom t4-\binom{t-2}2\left(\binom t2-a_2\right).
 \tag{2}
$$
Indeed each edge discharges at most one unit per containing four-set.

For each independent pair consider its $r$ common nonneighbors
outside the pair. In the graph induced on them let $l$ and $u$
be the numbers of independent pairs and triples. Summing over the
initial pairs gives
$$
 \sum r=3a_3,\quad \sum l=6a_4,\quad \sum u=10a_5,\qquad
 \sum\binom r2=6a_4+N_1 .
$$
In the last identity a four-set with one edge is counted just at
the pair opposite that edge. For an integer $s\ge1$,
$$
 \binom r2-sr+\binom{s+1}2=\tfrac12(r-s)(r-s-1)
 \ge \rho\left(u-\tfrac{s-1}{3}l\right),
$$
where we may take $\rho=0$ or, for $s+2\le t-2$,
$$
 \rho=\min_{s+2\le j\le t-2}\frac{3(j-s)}{j(j-1)}.
$$
Indeed $3u\le(r-2)l$, and for $r\ge s+2$ also use
$l\le\binom r2$. Summing gives the linear lower bound
$$
 J_0\ge 3s a_3-\binom{s+1}2a_2-4a_4+
 \rho\left(10a_5-2(s-1)a_4\right). \tag{3}
$$
The correction lets the same bound work both when the zero group
has very few independent four-sets and when it has many.

## Two stages of cloning

Put $a=(t,a_2,a_3,a_4,a_5)$ for $G[A]$.
Fix $t$ and substitute a single linear lower bound (2) or (3)
for $J_0$ throughout. In minimizing this relaxed left side of (1)
we may assume $G[A]$ is a union of cliques. For adjacent vertices
in $A$ with distinct closed neighborhoods in the whole graph,
move their true-twin classes entirely to one type or the other.
All independent-set terms are affine in the split of their combined
size, because a set uses at most one point in the combined clique.
The edge count is affine as well. A minimizing endpoint increases
the sum of squares of twin class sizes in $A$. This proves the
claim by taking a maximizer of this tie breaker. No balance is
assumed here, since the cliques can have different external links.

For each resulting partition we know $a$. To lower-bound the rest
of the expression use several affine inequalities of the form
$$
 I_5(G)+pE+z(pR+J_1)\ge b+z\,w\cdot a . \tag{4}
$$
We may use the strongest one **after** the first cloning step.
These inequalities themselves hold on all graphs, with unrestricted
$t$. To compute $b$ at a supplied slope $w$, minimize the left side
minus $z\,w\cdot a$. Truncate crossing multiplicities to two.
Clone again, this time allowing a vertex to inherit both the
neighborhood and the multiplicity of its model. The terms are still
affine, using true twins of the same multiplicity for the tie breaker.
Now the entire graph is a union of cliques, each homogeneous in
multiplicity.

On the cliques outside $A$, changing all multiplicities to one
costs $p+a_3$ per vertex in $pR+J_1$, and changing all to two
costs $2p$. Choose the cheaper uniformly. Within either group the
clique sizes can be balanced. Indeed with labels fixed and two sizes
of fixed sum, each term is affine in their product. A nonnegative
coefficient permits merging and a negative coefficient favors sizes
differing by at most one. Use a minimum with the fewest cliques.
This proves the two-group formula in `affine_bounds`.

## Replay details

[forty.py](forty.py) stores 18 slopes in units of $10^{-5}$, found
by linear programming. It recomputes every intercept from the two
balanced partitions with integer arithmetic. For each $z$, the
`TESTS` row ends at $t=m$. Zero means (2), a positive value means
(3) with $\rho=0$, and a negative value means (3) with $s$ the
absolute value and the positive correction. For smaller $t$ the
ordinary [balanced clique price](five.md#single-demand-certificates)
plus $zp(m-t)$ already suffices. The checker generates every
partition in the first step and takes the best verified affine
inequality for that partition. No optimization software is needed
for the replay.
