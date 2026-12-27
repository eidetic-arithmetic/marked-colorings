# Independent sets with groups of incident edges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [first failure](heavy.md#theorem) at rank five, a point of
weight five requires $14\le n\le22$. Thus the remaining joint test is
$$
\begin{aligned}
 \chi_{26}(KG(n,5))&=6n-8 &&(14\le n\le22),\\
 \chi_{21}(KG(n,5))&=5n-8 &&(23\le n\le36).
\end{aligned}
$$
We eliminate the [nine remaining profiles](laminar.md#result) at
23 and 24. The graph argument below also works for other uniformities.
The marks enter separately, when a forced extension of an ordinary
pair lands on a site already served twice.

## Independence with designated stars

Let a loopless multigraph on $m$ vertices have $e$ edges counted
with multiplicity. Suppose disjoint groups of edge **copies** have
been specified, each group having a common endpoint. The endpoint
can be different for each group. Vertices, pairs and even the
centers of groups can agree between groups. We want a lower bound
on the number of independent $k$-sets.

First let $J_k(m,e)$ be the nonnegative integer lower bound from
supporting lines through the points
$(\#\text{edges},\#\text{independent } k\text{-sets})$ of balanced
unions of cliques. Use only lines of nonpositive slope below all
points, taking the ceiling of the maximum and including zero.
This works by [cloning](five.md#single-demand-certificates) with
any nonnegative price per edge. Repetition can only raise that
price. Parts numbering fewer than $k-1$ give zero independent
sets with more edges than at $k-1$ parts and can be omitted.
Use zero whenever $m<k$.

Given group sizes in nonincreasing order, use the baseline $J_k$,
or shorten or discard groups and use the resulting lower bound.
Here is a further lower bound. Select a group of size $t$ and
write $D$ for its center. For each $t\le d\le e$, remove that
group and discard the $d-t$ largest remaining groups, stopping
at the empty list. Call the result $L_d$. If $F_k$ denotes a
lower bound with the indicated groups, we may use
$$
 \min_{t\le d\le e}
 \left(F_k(m-1,e-d,L_d)+J_{k-1}(m-1-d,e-d)\right).
$$
Indeed take $d$ equal to the degree of $D$ with multiplicity.
Deleting $D$ spoils at most $d-t$ further groups. The intact
groups dominate $L_d$ entrywise after discarding extra groups,
so we can retain those sizes. This counts independent sets
avoiding $D$. For sets containing $D$ choose $k-1$ points in its
nonneighborhood, of size at least $m-1-d$, with at most $e-d$
edges. The same supporting lines apply.

The routine [stars](star_prices.py) uses $k=5$, $a$ groups of
five and $b$ of four. It selects the largest group. It also tries
shortening a five to four and discarding a four. For example
with $m=20,e=24$, four five-edge groups already give at least
3215 independent five-sets, up from 2376 without groups.

## Paying for the groups

Use the [layer calculation](laminar.md#several-marks) and its
notation. In the graph of ordinary transversal pairs let $a,b$
count classes supplying five and four ordinary pairs respectively.
These are stars. Write $E$ for the edge count, $O$ for the ordinary
price, $S=10^6$ and $P$ for the edge credit. Use an interval
$\ell\le E\le u$. Discount each five-edge group by $R_5$ and
each four-edge group by $R_4$ in the class allowances. In place
of the ordinary graph minimum add to the demand
$$
 \min_{\ell\le E\le u,\ 5a+4b\le E}
 \big((S-O)F_5(m,E,a,b)+PE-R_5a-R_4b\big).
$$
At $E>45$ we use only $PE-\lfloor E\max(R_5/5,R_4/4)\rfloor$.
Both endpoints suffice there by monotonicity.

## Saturated sites on one unit layer

Fix a mark $y$ of weight one other than $x$. On sets consisting
of $y$ and four ordinary points the demand is two. As in
[the group calculation](laminar.md#the-other-unit-layers), let
$a_i$ be the positive sizes of the groups of ordinary neighbors
of $y$ in the different colors, $r=\sum a_i$, and $V$ the lower
bound on excess from those groups. Call a four-set saturated if
it meets at least two groups. Each further color with **no group
at this mark** wastes a membership whenever one of its ordinary
pairs lies in a saturated four-set. It suffices to count distinct
such four-sets separately within each further color.

Use zero as a lower bound per ordinary pair if $r>m-6$ or the
list is empty. Otherwise we can use
$$
 w=\min_{0\le d\le\max_i a_i}\left((m-4)d-\binom{d+1}2
              +e_2\big(((a_i-d)_+)_i\big)\right),
$$
where $e_2$ is the second elementary symmetric function.

To prove this, first place the vertices of the further color's
ordinary pairs outside all groups. There is room for six such
vertices. This cannot increase the number being bounded. Swap a
used vertex of the star or triangle lying in a group with an unused
vertex outside all groups. Match the four-sets before and after by
the same transposition. A set gaining the vertex in the group at
the expense of the unused vertex must already contain an edge
avoiding both if it contained an edge before the swap. In that
case its partner also contained an edge, so the summed count on
the two sets is unchanged. In all other cases the count cannot
increase.

Suppose the star has $t$ ordinary edges. Among $M=m-1-t$ remaining
points let $d$ lie in at least two groups. At least $(a_i-d)_+$
points lie just in group $i$. Choose the center, one leaf and a
pair among the remaining points. At least
$$
 dM-\binom{d+1}2+e_2\big(((a_i-d)_+)_i\big)
$$
pairs suffice, by using a repeated point or two different single
groups. Also count the center, two leaves and one repeated point.
After division by $t$ the coefficient of $d$ becomes
$M+(t-1)/2\ge m-4$. For a triangle take two triangle points
and a pair outside, with $M=m-3$. Only $d\le\max a_i$ need be
tried since the last term then vanishes and the first two terms
are nondecreasing up to $d\le m-6$.

## Combining the two counts

Write $c_j$ for the number of groups of size $j$ at $y$. If $s_y$
ordinary pairs belong to colors with a group there, then
$$
 s_y\le 4c_1+c_2,\qquad
 \text{excess at }y\ \ge V+w(\ell-s_y)_+ .
$$
Indeed a star centered at an ordinary point with leaf $y$ has at
most four ordinary edges. A triangle using $y$ and two ordinary
points has one. No other positive contribution to $s_y$ occurs.

Add a levy $D$ per such excluded edge to the class allowances.
At unit-layer price $Y$ charge back per mark the maximum of
$$
 \sum_{j=1}^5 p_jc_j-YV-Yw\ell
              +(Yw-D)_+\min(\ell,4c_1+c_2).
$$
This dominates the group discounts less the levy and the wasted
price by optimizing over $s_y$. The truncation of the earlier
group enumeration still works since $w=0$ above $m$. The costs
for different $y$ refer to disjoint layers.

For $(q,z)=(3,2)$ the marks off $x$ are a unit and a double.
Use the group discount only for the unit. In computing each class
allowance we can omit one group among the other marks, since
the groups of a given color have equal size when there are several.
For a four-leaf star centered at one of the two marks the center
must be the unit. Indeed there is an ordinary leaf and only $x$
can match the weight of the double, contrary to
[one-trace repair](repair.md#exceptions-through-a-common-trace).
So in this case include its group. Charging the levy even at the
double is harmless. For the [three-leaf bound](laminar.md#several-marks)
at $x$ with two further marks, the proof that at most
$\binom{m-5}2$ additional pure link members are possible uses
only positivity of those two marks and $q<10$.

## Replay

Run `leancap-run python3 -B laminar.py` or the full
`leancap-run python3 -B five.py`. Each [price row](star-prices.txt)
gives $n,q,z,\ell,u$, then the previous [several-mark prices](laminar.md#several-marks),
then $D,R_5,R_4$. The routine `star_rows` requires consecutive
intervals starting at zero and ending at least at five times the
number of colors. All 15 strict comparisons use integers. The
smallest margin is $10449624$ in scale $10^6$.
