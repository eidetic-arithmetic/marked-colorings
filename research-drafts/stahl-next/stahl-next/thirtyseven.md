# Repeated traces and a double mark at 37 points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 37 cannot be the first failure of the rank-five residue-four
formula. The earlier [price calculations](five.md#single-demand-certificates)
leave 20 profiles, with $W-z=0,1,2$ and respective supports
$1\le z\le8,7,5$. The palette has $28+W$ names.
Run `python3 -B thirtyseven.py` or the full `python3 -B five.py`.

The main improvement is to charge four pairs when an exception
list is too long to discard but contains a repeated four-point
trace. This is useful even if none of the purchased pairs is a
transversal. A second use of the pair price allows the removal of
a two-leaf class at a double mark.

## Repeated traces

Let $F$ be any nonstar intersecting family of five-sets on 37 points.
There is a list of pairs with
$$
 1300\cdot\#\{\text{pairs}\}
 +\#\{S\in F:S\text{ contains no listed pair}\}\le6523. \tag{1}
$$
Enlarge to maximality. Write $P=1300$. We may assume that every
point $x$ has more than 23 exceptions, meaning members missing $x$.
Otherwise buy the five pairs from $x$ to one exception, costing
at most $5P+23$. If at least $a$ exceptions extend the same
four-set $R$, buy $xr$ for $r\in R$. Any remaining member through
$x$ must contain all $a$ tails outside $R$, so for $a=2,3$ its
remaining choices number at most $\binom{30}2,29$ respectively.

The following observation applies in two different cases. Suppose
a family $H$ consists of covers of a graph with more than twice
its maximum degree in edges. Branch on one endpoint of an uncovered
edge, three times. No set of two vertices covers the graph. Thus
some triple lies in at least $\lceil |H|/8\rceil$ members.

**One transversal pair.** For the pair $xy$ consider the two
[cross-intersecting links](pair-approximation.md#one-transversal-pair)
on 35 points. If one link has at least nine transversal pairs
it has size at most $V(35,4,9,4)=64$ by the
[cover bound](pair-approximation.md#two-counting-rules).
Say this link consists of the exceptions at $x$ with $y$ omitted.
The transversal graph has maximum degree at most four, so three
members share a triple by the observation. Reinstate $y$ to find
a repeated four-set. Charge $4P+64+29$. Otherwise the
[two-endpoint purchase](thirtyeight.md#a-cheaper-list-of-pairs)
with both pair counts at most eight costs at most 6500.
Without purchasing anything extra the sum of the two link sizes
in this latter case is at most 6546, used below.

**All transversal triples through $x$, no transversal pair.**
The graph $G$ of transversal pairs of the exceptions has maximum
degree at most five. If it has at least eleven edges the number
$g$ of exceptions is at most $V(36,5,11,5)=1025$.
At least $\lceil g/8\rceil\ge3$ exceptions share a triple $T$.
Consider the graph of their remaining pairs.

* If it contains a matching of size three, buy the three pairs
  from $x$ to $T$. At most $8\cdot30$ further members through
  $x$ hit the three matching edges while avoiding $T$. The total
  is at most $3P+1025+8\cdot30$.
* Otherwise if $g\le64$, two of the remaining pairs meet. A
  four-set repeats, at cost at most $4P+64+\binom{30}2$.
* If $g>64$, at least nine edges are present. The endpoints of
  a maximal matching cover the graph and there are at most four
  such endpoints. At least three edges thus have a common point.
  The bound is $4P+1025+29$.

All three bounds suffice. For at most ten edges the
[earlier common-point calculation](thirtyeight.md#a-cheaper-list-of-pairs)
in `purchase.common_point`, with $p+d+e-1\le10$, gives 6506.

## The remaining class bounds

The [integer check](repeated_core.py) also treats the following
cases. The graph notation and hitting bounds $V,H_r$ are as in
[the two counting rules](pair-approximation.md#two-counting-rules).

**Minimum transversal size four.** Fix a transversal $U$ of size
four. Put $m=33$. For $i\in U$ let $C_i$ consist of outside parts
of members missing $i$. It has rank at most four and no transversal
pair. Write $B_i$ for the triples meeting every member of $C_i$,
so every extension of $i$ by such a triple is a transversal.
The four-sets at trace $i$ hit $C_i$. If $|B_i|\le32$, order
the first three choices as in the hitting bound. Each of at most
$4^3$ branches has at most four last choices unless the triple
already hits $C_i$, in which case it has at most $m-3$. Each
such triple follows a unique ordered branch. This gives
$4^4+32(m-7)=1088$.

If instead $|B_i|>32$ for some $i$, no pair hits $B_i$.
Indeed each fixed point occurs in at most $4^2$ of these triples,
by making two further choices from unhit members of $C_i$.
The singleton traces other than $i$ must hit $B_i$, giving at most
$H_3(m,4,0)=729$ each. Trace $i$ contributes at most
$H_4(m,4,0)=1632$. Hence the singleton sum is at most
$\max(4\cdot1088,1632+3\cdot729)$. The
[complementary pair calculation](pair-approximation.md#minimum-transversal-size-at-least-four)
gives at most 558 per opposite pair of traces. Adding $4m+1$
gives 6159. Minimum transversal size five costs at most $5^5$.

**Transversal triples with no common point.** Use the
[three patterns and trace bounds](pair-approximation.md#triple-transversals-without-a-common-point)
with $h$ outside points. For precision, put
$M=\binom h3-\binom{h-3}3$, $L=\binom h3-\binom{h-2}3$.
Classify each nonempty pair trace by the size of its link of
outside triples, and retain this information for all disjoint
traces simultaneously.

| Link size | Bound on each disjoint pair link |
|---|---:|
| 1 | $M$ |
| 2 to $3(h-2)$ | $L+h-2$ |
| Greater than $3(h-2)$ | $\max(\binom{h-1}2+4(h-2),9(h-2))$ |

The second line uses two distinct triples. The third uses two
meeting in at most one point. For a trace without a disjoint
supported pair just use $L$. For each assignment of types
try buying up to three supported pairs. Drop all traces containing
a bought pair, retaining the bounds supplied by the whole original
support. For triple traces the bound is $\binom h2$, reduced
to $\binom h2-\binom{h-3}2$ if a disjoint pair is supported,
or to zero if the trace misses a prescribed transversal.
Complementary triple traces on six points have combined bound
$\binom h2$. Count all remaining extensions of larger traces.
The three pattern maxima in order of increasing ground size
are 5080, 6291 and 6223.

Finally use the [basic class bounds](five.md#normalization-and-capacities)
for a triangle or a pair star with at least two leaves, buying
the actual transversal pairs. This proves (1).

## A pair in place of an entire exception list

Use the [same reduction](thirtyeight.md#reducing-the-mass) as at
38, always keeping the original maximal classes. Stop at
$W=z\le5$. Otherwise consume a mark unit and remove its class
when any applicable row below permits this.

| Situation | Sufficient class at a current mark | Loss allowance |
|---|---|---:|
| $W\ge7$ | five leaves | 1 |
| $W\le6$ | at least four leaves | 32 |
| $(W,z)=(3,2),(2,1)$ | at most 64 exceptions at the mark | 64 |
| $(W,z)=(2,1)$ | at least two leaves | one ordinary pair |

At mass at most six use the four-leaf row first if applicable.
The profiles stay in the stated ranges. Before reaching mass three
the loss is at most $2+3\cdot32$. At mass three one more removal
costs at most 64. Thus the allowance is 162 except for a possible
final removal at $(2,1)$. This leaves one unit on the same point,
so two of the leaves there form an ordinary pair. Add that pair
to the lists for the remaining classes. It supplies a membership
at every exception of the removed class. This costs only $P$,
giving a total allowance of 1462 also covering the 64-loss option.

For the unit cases apply [the unit graph bill](thirtyeight.md#unit-mark-bills)
with (1). Additional pairs used just for counting may be given
all their extensions, even when the resulting classes cease to
be intersecting. The extra pair above has its own name in this
count. The exact margins in order of support size are
$1631,1786,1563,178,285$, all exceeding the applicable allowance.

## The crossing cases

If no step applies outside those five profiles, use
[the other simultaneous bounds](thirtyeight.md#the-other-profiles).
At $(W,z)=(3,2),(2,1)$ refine a class whose only transversal pair
joins a marked and an ordinary point. Either the two links have
combined size at most 6546, or one endpoint has at most 64
exceptions. In the latter case that endpoint is ordinary by the
stopping rule. Buy all five pairs from it to one exception,
including the original crossing pair. Take the union of their
extensions and allow 64 further memberships. For each mark there
is at most one crossing pair of this class, so the within-class
duplicate correction is zero. This is the `cross_link` option
in [five.py](five.py). The rest of the argument needs only
the membership upper bounds and crossing multiplicities.

For each row of [thirtyseven.py](thirtyseven.py) the checker
uses the applicable maximum number of leaves at a marked center
and verifies a margin strictly greater than 162, including the
rebate for either distribution of two excess units when possible.
This excludes the remaining profiles.
