# Pairs at both endpoints

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 38 cannot be the first failure of Stahl's formula for rank five
and residue four. The [price list](prices.txt) and the earlier
[reductions](five.md#single-demand-certificates) leave 18 profiles.
For $z$ marked points and mass $W$, these are
$$
 W-z=0,1,2,\qquad 1\le z\le 8,6,4
$$
respectively. The number of classes is $29+W$. Run
`python3 -B thirtyeight.py` for this step, or `python3 -B five.py`
for the full reduction.

## A cheaper list of pairs

On 38 points, for every maximal nonstar intersecting family $F$ of
five-sets there is a list of pairs with
$$
 1490\cdot\#\{\text{listed pairs}\}
 +\#\{S\in F:S\text{ contains no listed pair}\}\le7516. \tag{1}
$$
The list need not be intersecting. In particular, when $xy$ is the
only transversal pair we can choose additional pairs both at $x$ and
at $y$. Use the notation and the [two counting rules](pair-approximation.md#two-counting-rules)
from the 39-point lemma. In $H$ we can limit the first index to
$0\le i<3$ whenever one of the sets to be hit has size at most
three. The second index still ranges from zero to three.

Set $P=1490$. If at most 66 members miss one point, use five pairs
to one exception as in [pair approximation](pair-approximation.md#lemma).
This costs at most $5P+66=7516$. Assume henceforth that the diversity
exceeds 66. Use the [old bounds](five.md#normalization-and-capacities)
for a triangle or at least two edges of a pair star. Transversal
number five again costs at most $5^5$. The other bounds in
[purchase.py](purchase.py) are as follows.

| Case | Upper bound on the left side of (1) |
|---|---:|
| One transversal pair | 7450 |
| Minimum transversal size four | 7113 |
| Triple pattern on four points | 5960 |
| Triple pattern on five points | 7268 |
| Triple pattern on six points | 7093 |
| Triple transversals with a common point | 7447 |

**One pair.** Buy $xy$. Use the [two links](pair-approximation.md#one-transversal-pair)
on 36 points. If the first has $i$ transversal pairs and the second
has $j$, the first has size at most $\min(V(36,4,i,4),H(36,4,j))$.
Skip if this bound or its reverse is at most 66. For $i>0$ an
alternative for the first link, say at $x$, is to take any of its
transversal pairs $uv$ and buy $xu,xv$ for $2P$. The choice at
$y$ is independent.

**Four.** In the [four-point trace calculation](pair-approximation.md#minimum-transversal-size-at-least-four)
enumerate the 64 supports of pair traces. For singleton $i$ the
shorter first branch is available if some supported pair avoids $i$.
For complementary pair traces use zero for two empty sides and the
single-side bound for just one nonempty side.

**Triples with no common point.** In each support of the
[three patterns](pair-approximation.md#triple-transversals-without-a-common-point)
try purchasing zero, one or two supported pairs. Drop every trace
containing a purchase. The original support still gives all the
bounds from hitting opposite traces. Pair up only surviving pair
traces when using the two-family bound. For complementary triples
the same combined bound still applies, with zero on a purchased side.
The calculation is `three_cover` in [pair_approximation.py](pair_approximation.py).

**Triples through one point.** Follow the [common-point calculation](pair-approximation.md#triple-transversals-through-a-common-point)
with $m=35$ outside points. The same edge cutoff applies since
$V(37,5,16,5)=66$. Use four refinements.

1. Record separately whether $B_x,B_i,B_j$ are nonempty. If $B_v$
   is present then $A_v$ admits the shorter first branch.
2. For $A_i$ or $A_j$ with common intersection of size $c$, all
   these $c$ points are neighbors of $j$ or $i$ respectively in the
   graph of triple transversals through $x$. Thus each covers at
   most $d-1$ of the $p$ edges away from $i,j$. Also use the bound
   $V(m-c,4-c,p-c(d-1),\min(4,d))$.
3. The members missing $x$ are counted by $|A_i|+|A_j|+|B_x|$.
   Their upper bound must exceed 66.
4. Buy neither, one or both of $xi,xj$. This replaces the allowance
   $\binom m2+|B_i|+|B_j|$ by its minimum with
   $P+\min(|B_i|,|B_j|)$ and $2P$.

## Reducing the mass

Keep the original maximal enlargements for this step. Stop at
$W=z\le5$. Otherwise remove a pair star centered at a mark and
consume one unit there whenever the leaf count reaches the following
threshold.

| Situation | Threshold | Maximum losses per removal |
|---|---:|---:|
| $W\ge7$ | 5 | 1 |
| $(W,z)=(2,1)$ | 3 | $\binom{34}2=561$ |
| All others | 4 | 33 |

Every exception avoids the center and contains the leaves. The profile
stays in the stated ranges. At most $2+4\cdot33=134$ losses occur
before the special removal and at most 695 after it. That last
removal always leaves just one unit mark.

## Unit mark bills

For $z=1,\ldots,5$ use (1) and the [graph bill at 39](thirtynine.md#up-to-three-unit-marks).
Its duplicate-edge allowance needs a change. For a fixed mark let
$A$ be the $t$ ordinary points having zero crossing multiplicity,
and let $a_j=I_j(G[A])$. Among the demands paid for by
$J_0+J_1$, an extra copy of an ordinary edge can only reduce
the bill on four-sets inside $A$ inducing exactly that edge.
Use
$$
 J_0'=2a_4+\eta N_1(G[A]),\qquad
 \eta=\min\left(1,\frac{P}{z\binom{t-2}2}\right)
$$
with $\eta=1$ for $t<4$. Each repeated edge can now cost at most
$P/z$ at this mark, so $P$ suffices across all marks. The first
cloning step holds $t$ fixed, so this factor is fixed as well.

In [thirtyeight.py](thirtyeight.py) the tests have the same meanings
as [at 40](forty.md#replay-details), with 99 for the trivial bound
$2a_4$ and a tuple for the mean of its listed bounds. If the test
gives $J_0\ge L$ use $J_0'\ge 2(1-\eta)a_4+\eta L$. Now
[the two cloning steps](forty.md#two-stages-of-cloning) give margins
$909,1400,2304,1092,199$ above $(29+z)7516$. Each exceeds the
applicable loss allowance.

## The other profiles

If removal stops outside the five unit cases, apply
[simultaneous crossing prices](five.md#several-simultaneous-unit-marks)
on the actual transversal pairs. At mass two on one point at
most two leaves are allowed at a marked center. Two other changes
are useful.

* At a marked center with $t=2,3,4$ leaves there are at most
  $\binom{h}{5-t}$ members off the center, $h=37-t$. For $t=2$
  subtract $\binom{h-4}3$, because one member through the center
  avoids both leaves, else the leaves would form a transversal pair
  and we would have a triangle. Every member off the center hits
  the other four points of this member. If there is a marked leaf
  all members are marked. Thus in each case we can charge at the
  marked rate all but the stated number of exceptions, retaining
  the old duplicate correction on actual transversal pairs.
* Besides the [single and double rebates](forty.md#reduction-to-unit-marks),
  at a triple mark the waste threshold is four. For $r\le m=38-z$
  the balanced waste is zero. It continues with slope
  $\binom{m-1}3$ thereafter, so the rebate at discount $u$ is
  $um$. For $W-z=2$ take the worse total rebate from one triple
  or two doubles when both profiles exist.

These refinements are in the common `multi_crossing` routine of
[five.py](five.py), also used at higher orders. The remaining
thirteen rows have margin above 134 in units of the full membership
price. Together with the unit bills this finishes the proof.
