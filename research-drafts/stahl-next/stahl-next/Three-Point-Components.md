# Ninety with arbitrary changes on three moving points

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Partially color the five-sets on twelve points with three
colors, different on disjoint sets. At a miss, label the
pairs of the exterior by the colors of the other five
exterior points, with blanks at misses. A rainbow triangle
makes a miss active. Assume at every active miss that
each exterior point sees two labels and any pair missing
different labels is labeled. The missing labels are the
exterior colors.

A state at an active miss chooses one representative per
color. The four remaining exterior points are its opposite
set. Join active misses differing in one point when they
have states with the same opposite set. A component is
mixed if a common exterior point changes color along one
of its edges.

**If the members of each mixed component have at least
two common points, there are at least 90 misses.** As in
[the two-point theorem](Two-Point-Components.md#theorem)
we may also allow the previously treated alternatives on
components with smaller common intersection, now including
[all mixed components on at most seven points](Two-Exterior-Points.md#theorem).

Assume at most 89 misses. By the two-point theorem and
its [combination argument](Singleton-Factor.md#combining-components)
we need only price a mixed component $J$ whose members
have intersection $R$ of size exactly two. This includes
components with changes involving all three colors.

## The ten-point representation

Let $V$ be the other ten points. Write $e$ for the
**triple** in a member $R\cup e$, referring to $e$ as
an edge of the resulting hypergraph. As in
[the graph representation](Two-Point-Components.md#the-incident-edges-and-opposite-sets),
the assignment $a(e+x)$ at $x\in V-e$ is well-defined
on four-sets. For a five-set $F\subset V$, let $c(F)$
be the color of $V-F$, zero for a miss. At $e$ two
different assignments at $x,y$ require the third label
on $e+x+y$. Equal assignments forbid their common color
there. Also $c(F)$ and $c(V-F)$ cannot be equal positive
colors, since both now represent five-sets.

For representatives $x,y,z$ at $e$ mark $K=e+x+y+z$
as a block, recording the opposite four-set $B=V-K$.
For $u\in K$ the color of $B+u$ is $c(K-u)$. Every
choice of three extensions of different colors at $B$
gives an edge of $J$ by changing one representative at a
time. Thus the three points giving the extensions must
have their indicated assignments at the edge complementary
to them in $K$.

Write $m,d$ for the numbers of edges and blocks and $w$
for the number of forced zero labels $c(F)$. Since
$B+r$ is missed for every $r\in R$, we have
$$
                         m+2d+w\le89.                          \tag{1}
$$
The three summands count sites with two, one and zero
points of $R$, respectively. Each edge has at least
five states and every block has at most eight. Indeed
the block has only six points to supply the three
nonempty groups of colored extensions. Thus $5m\le8d$
and $m\le39$.

## Anchoring at a largest product

Write $p_e$ for the product of the three class sizes at
an edge, and $p$ for the maximum over the component.
There is a nonpreserving effective exchange with one
end of product $p$. Start at any maximum and follow
a path up to and including the first change. Prior
steps preserve every class size. Among such exchanges
with one end of product $p$, choose one maximizing
the number of common exterior points changing color.

Use [the same 56 starts](Two-Point-Components.md#enumerating-the-graph)
on the six common exterior points. On $V$ use bit masks
7 and 11 for the two initial edges. At each recorded
edge require product at most the larger initial product.
If this maximum is five, the entire component has type
$511$ and is already paid. For two recorded edges
differing by one point, one of maximal product, use
the [intersection criterion](Effective-Swaps.md#the-exchange-rule).
If each of the two colors other than the exchange color
occurs unchanged somewhere in the common exterior, the
exchange is effective. It cannot have more changes than
the initial pair.

The branching in [three_point_components.cpp](three_point_components.cpp)
is that of [the two-point search](Two-Point-Components.md#enumerating-the-graph)
with four-set assignments, five-set label domains and
six-set blocks. Whenever a positive label is fixed,
exclude it on the complementary five-set. At every
recorded edge check all pairs, including assignments
inherited from other edges. List its blocks and include
their five-faces in the tests. Propagate known triples of
differently colored extensions. Complete a required edge
of fewest unknown assignments, or if none remains choose
a test with fewest remaining options among the undecided
labels and try them all. Keep only empty common
intersection of the recorded edges in $V$.

As before the resulting rows give the whole component,
since every effective neighbor must be found. Discard
those already saving 1496 per member with only same-class
erasures. A color untouched by changes along exchanges
can be recognized by membership on $B$ at all the
states of each block. If it has size at least four,
apply [the four-class result](Four-Pivots.md#theorem)
or the $511$ price. If its support exceeds its size by
at least two, use [independence](Separated-Factor.md#independent-exchanges)
and [the independent color theorem](Singleton-Factor.md#theorem),
since at most one moving point remains. Minimize the
list of triples of exterior masks as
[before](Two-Point-Components.md#removing-previously-covered-cases).

The pruning inside this search uses the following two
further bounds, also valid at partial assignments.

## Two copies of each four-set

Given a subset $p\subset V$ of size three or four,
exclude every positive color already fixed on a five-set
in $V-p$. Equivalently, take out every known positive
$c(F)$ with $p\subset F$. These exclusions apply to
$R\cup p$ for triples and to **both** sites
$$
                        X_r(p)=p+r,\qquad r\in R
$$
for four-sets. If all colors are excluded, count these
sites as missed, except where already counted in (1).
Call such triples booked, and mark the four-sets used
when both their sites have been counted, including the
opposite four-sets in (1).

If two unused four-sets are disjoint and have the same
single remaining color, they cost two more misses.
Indeed each site of one is disjoint from the site of
the other using the opposite choice in $R$. Take
disjoint pairs of such four-sets greedily in increasing
integer mask order, marking both used.

There is another test at a listed block $K$, $B=V-K$.
For $R=\{r,s\}$ suppose $D=B+r$ active. At $s$ its
exterior assignment must be among the remaining colors
for $B$, since the pair $s,x$ has label $c(B+x)$ for
every $x\in K$. Whenever $B+x$ has known positive
color $i$, that color must be the exterior assignment at
$x$. A candidate assignment $j\ne i$ at $s$ therefore
requires the third color still available in the label
domain of $c(B+x)$.

If no candidate remains, neither $B+r$ nor $B+s$ can be
active. At a state $e,x,y,z$ of this block use the three
four-sets
$$
                           e+x,\ e+y,\ e+z .
$$
For each choice of point in $R$, at least one of the
three corresponding sites must be missed. Indeed
surviving sites have the indicated exterior colors by
the opposite palettes at the member extended by each
representative. If all survived they would give a
rainbow triangle at the opposite site using the other
point of $R$. This counts two more misses whenever all
three four-sets are unused, after which we mark all
three used. These counts use distinct sites and apply
without deciding any still open label.

## An unresolved face costs a miss

Suppose $F$ is an undecided five-face of a listed block.
We may charge **one** more miss if each positive option
$i$ in its label domain can be handled as follows.

Choose a listed block $K=F+u$, and points $x,y\in F$
with $c(K-x),c(K-y)$ already the two other colors.
Require the triple $e=F-x-y$ to be neither a required
edge nor booked. If $c(F)=i$ then $u,x,y$ are three
differently colored extensions at $V-K$. Hence $e$ must
be an edge and $R\cup e$ a miss. The choice of $K,x,y$
may depend on $i$.

To use this charge, book the chosen triples for all
positive options at once. The alternative $c(F)=0$
pays the charge directly at $V-F$. Different charged
faces have distinct direct sites and disjoint sets of
booked triples, so the charge is simultaneous. The
checker processes faces in order of domain size, breaking
ties in listing order. This argument pays for a face
even when there is no forced blank and no forced edge
there yet.

## The price needed for the remaining cases

The possible extension multiplicities at one block
are now
$$
                   111,211,311,221,411,321,222 .
$$
In the [bill table for E and H](Active-Row-Closure.md#the-bills-from-e-and-h)
only $111,211,311,221,321$ can occur. The E bill is
at most 182 and the H bill is at most 24. The
[chosen F or G](Active-Row-Closure.md#a-sharper-ordinary-reserve-for-f-and-g)
sends at most 912 to any member and can coexist with
at most one E by the [source counts](Active-Row-Closure.md#the-four-sources-of-charge).
Each crossing uses one of five distinct
four-faces at the receiver. Thus when this chosen source
has a crossing bill the total is at most
$$
                     912+182+3\cdot24=1166.
$$
A nonpreserving exchange from that source costs 405
instead and cannot coincide with its crossing bill.
Even allowing two E and five H bills with 405 gives
less than 1166. This rate also suffices for the earlier
packing requirements.

Use [the two-point price](Two-Point-Components.md#pricing-an-exchange-one-representative-at-a-time)
at the remaining components. Its cancellations and
reversed-column savings apply to each single change
of representative, regardless of how many other choices
the block permits.

## Final tests on the whole ground set

In [three_point_components.py](three_point_components.py)
recover all blocks from the listed rows. At each $B$
prescribe all the extension colors, with zero on every
other extension. These are determined by the rows.
Indeed a positive extension occurs as a representative
at some state in this block by the exchange rule. Also
prescribe the members as misses and repeat the exclusions
on triples and four-sets using these fixed colors. If all
three colors are excluded, prescribe the corresponding
miss or misses. Denote the number of prescribed misses
by $M$.

Form disjoint groups of unprescribed sites. Each requires
at least one miss.

* For a four-set with singleton list use one copy on
  each side of a bipartite graph, omitting the opposite
  four-sets. Join disjoint four-sets with equal list.
  Use a matching obtained by augmenting paths, taking
  the two indicated sites as a group on each matched edge.
  The copies on opposite sides use different points of $R$.
* At a block apply the inactivity test above to the two
  opposite misses. We can also force inactivity if two
  representatives $x,y$ have distinct colors and
  $K-x-y$ is itself an opposite four-set. Indeed the pair
  $x,y$ has blank label at either opposite miss. When
  inactive, use the same triples of sites as above, with
  either choice of point of $R$, adding a group whenever
  none of its sites are prescribed or used.

For $g$ groups the remaining budget is $89-M-g$.
If nonnegative, apply the same
[full coloring test](Two-Point-Components.md#coloring-the-remaining-cases)
as for two moving points. Include the four-set list
constraints and an explicit miss requirement in each
group. Count the misses of each group in unary and omit
the first output. Bound the combined other outputs and
the remaining ungrouped, unprescribed misses by the
remaining budget. The opposite activity implications
and symmetry comparisons apply unchanged. In particular,
an actual coloring taken least in the activity and miss
word under symmetries of the prescribed data and member
set satisfies all these conditions.

## Replay

Use CaDiCaL and the ordered RUP checker
[square_rup.cpp](square_rup.cpp).

~~~sh
g++ -std=c++17 -O2 -Wall -Wextra three_point_components.cpp -o /tmp/three_point_components
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run /tmp/three_point_components > /tmp/three_point_components.rows
leancap-run python3 -B three_point_components.py /tmp/three_point_components.rows --checker /tmp/square_rup
~~~

The search visits 36,158,791 nodes and reaches 11,419
leaves with empty common intersection in $V$. It keeps
5582 lists before identifying isomorphic copies. The
601 distinct lists have the following disposition.
The exchange prices pay the required 1166 per member
on average in 466 cases. In 29 more cases the miss budget
is already exceeded. This leaves 106 coloring tests.

The rows file has SHA-256
`b7292f80dac678a24ac85236751142ddec18845f24fbe4c62f9b7639f6fa3980`.
Use `--list` for the case indices, member counts, block
counts and residual budgets. The replay accepts inclusive
case indices `--start` and `--stop`.

| Members | Contradictions | Verified inferences |
|---:|---:|---:|
| 5 | 4 | 54358 |
| 6 | 10 | 112501 |
| 7 | 18 | 237678 |
| 8 | 12 | 50553 |
| 9 | 10 | 62746 |
| 10 | 16 | 145280 |
| 11 | 8 | 31368 |
| 12 | 5 | 21087 |
| 13 | 10 | 67523 |
| 14 | 5 | 18746 |
| 15 | 1 | 3574 |
| 16 | 6 | 35693 |
| 17 | 1 | 1998 |
| Total | 106 | 843105 |

Every mixed component under the new alternative is thus
either impossible or able to pay its full bill. Applying
the row accounting to all components gives a nonpositive
total, contradicting the required 146 units.
