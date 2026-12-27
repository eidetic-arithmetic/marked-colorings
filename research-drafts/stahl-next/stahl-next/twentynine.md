# Charging the cost of removing whole classes

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Order 29 cannot be a first failure of the rank-five residue-four
formula. In a [minimum-mass first failure](heavy.md#theorem)
the [support bound](rainbow-greedy.md#result),
[absence of triple marks](no-triple.md#theorem) and
[mass bound](mass-ten.md#theorem) leave
$$
              6\le z\le z+d=W\le10,\qquad b=20+W
$$
with $z$ positive points, $d$ of them double and the rest units.
We give certificates for all **15 profiles**, including the
four separately excluded by [the double-mark test](double-ten.md#result).

Use the [order-30 proof](thirty.md#result) with $n=29$, $m=n-z$.
Keep its exception cases, individual prices, pair prices and
[ordinary graph](thirtyone.md#the-common-ordinary-graph).
We strengthen the size and cycle bounds, and price whole lists
of classes that could be deleted simultaneously.

## Exception prices on two grounds

Use the [class notation](thirtytwo.md#the-ordinary-part-of-a-class)
$O_{tk}, M_{tk}, D_k$ for stars of transversal pairs at ordinary
or marked centers and for triangles. Here $t$ counts leaves and
$k$ counts marks among the leaves or triangle vertices. Give
each class a type from the
[deletion test](deletion-prices.md#theorem) when indicated.
The first three types charge individual exceptions and the last
three cover exceptions by the extensions of a fixed trace.

| Class | Exception count at the center | Type |
|---|---|---|
| $t=5$ | One | One loss |
| $1\le t\le4$ | Two | Two losses |
| $t=2,3$ | Three | Three losses |
| $t=4$ | At least three | Four-set |
| $t=3$ | At least four | Triple |
| $t=2$ | At least four | Pair |
| Triangle | Any | Pair |

With a single transversal pair use the smaller exception count
at its two ends. For a triangle choose an ordinary vertex if
possible and use the opposite pair. Leave $O_{00}$ and the
single-pair classes with at least three exceptions at both ends
unpriced in this calculation.

For each row use the [original capacity](five.md#normalization-and-capacities)
and the previous [ordinary restriction](retained-five.md#theorem).
At three or more exceptions also impose the
[sharper bounds](cross-mixed.md#retaining-the-exception-bound).
For the ordinary members of an ordinary-centered star apply them
on the $m+k$ points retaining the marked leaves. Thus if $R,U$
are the total and ordinary allowances beyond the forced pairs,
charge $S\min(R,U)+Y(R-U)_+$ as before, with $S=10^6$ and $Y$
the greatest price for a marked unforced membership.

For $M_{40}$ keep the [absent alternative](ordinary-paths.md#four-leaves-at-a-mark)
even if the ordinary trace case forbids any present $M_{40}$.
A present class has at least three exceptions, so only the
four-set type applies. At $z=6,d\le1$ omit $M_{43}$ entirely
by [erasure to five marks](rainbow-erasure.md#a-class-at-the-sixth-mark).
The center must be a unit by [repair](repair.md#exceptions-through-a-common-trace).

At $z=6,d=0$ use [the effect of a split](rainbow-erasure.md#a-split-exception).
In cases 4, 5 and 6 each $M_{33}$ has at least four exceptions
since some split exception contains its center. In case 3 the
only center with fewer than four exceptions is the mark omitted
from the split. Thus its three marked pairs contribute nothing
to the [additional price inside the split](thirty.md#pairs-inside-a-subset).
In both cases 3 and 8 use the lower bounds of one primary
pure class and one split, by [their definitions](thirty.md#six-unit-marks).

## Three simultaneous deletion tests

Apply the [maximum discount calculation](deletion-prices.md#the-maximum-discount)
with three independent vectors of six nonnegative prices. In
each collection the designated centers have total weight at
most the indicated $K$, counting each distinct center once.

1. Take classes centered at ordinary points, $K=0$. For a
   single pair joining a mark to an ordinary point omit the
   class, since the cheaper end need not be ordinary.
2. Add marked centers of four- and five-leaf stars. At six marks
   with $d\le1$ use $K=2$. Indeed [the six-mark restriction](unit-columns.md#six-marks)
   limits the four-leaf centers to two units in the absence of
   a marked Hilton–Milner class. In its presence
   [moving the center](moving-hm.md#theorem) gives at most one
   other such center, and there is [only one marked Hilton–Milner
   center](paid-block.md#theorem). Elsewhere use $K=W$.
3. Take every typed class with $K=W$.

For the one-loss count impose $h\le n-13+J$ by the same
[deletion test](deletion-prices.md#theorem). Take $J=0$ for
the first collection and when marked Hilton–Milner classes
are absent by the exception case. Otherwise use $J=z-5$ at
$6\le z\le9,d\le1$ by [the marked center bounds](marked-copies.md#result),
and $J=W$ in the remaining cases. Always $n-12+J\le27$.
Subtract every applicable discount from a class bill and all
three maxima from the requirement.

## Several double marks

The [one-double calculation](thirty.md#the-single-marks)
extends directly. Use all $u=z-d$ unit marks. Subtract
$3dZ\binom m4$ from the requirement with $0\le Z\le Y_1$.
For a class with $g$ crossing groups of size $j$ at different
marks use $a=(g-d)_+$ guaranteed groups at units, except
that $a=g$ for a marked center with at least four leaves
when $d=1$. Put $v=g-a$. In addition to the earlier charge
$(u-a)C_e-a p_j$ deduct
$$
       (d-v)ZN_e+v\min\{ZL_{m+1}(j),\ ZN_e+C_e+p_j\}.
$$
Omit the second term for $v=0$. Indeed at most $v$ groups
are at doubles. A group there forces all four-sets meeting its
ordinary entries. For each of these $v$ places occupied instead
at a unit we have the usual $N_e$ forced sites at the unused
double, one extra group discount and one fewer edge color
charge.

## Eight traces on a cycle

**Four triples and four four-sets on the same ground admit one
cycle with an edge inside each.** It suffices to build a linear
forest meeting the prescriptions and complete its paths. Use the
[cycle lemma](five.md#a-general-cycle-lemma), with the four triples
first. At steps indexed from zero we must avoid one crossing
of the cut of the penultimate four-set and two crossings of
the cut of the last four-set. The first two triples can each
avoid one specified cut.

If a triple and a four-set share a pair, prescribe that pair
for both. The ordinary schedule for one pair, three triples and
three four-sets works. If they are disjoint, place the triple
third and the four-set last. That triple already avoids the
last cut, leaving just two reservations for the first two
triples. In every other case fix one triple. Each of the four
four-sets meets it in a single point. Two use the same point.
Put these two four-sets last and start with the edge on the
other two points of the triple. This avoids both cuts, so the
second triple has just the final cut to avoid.

## Refining the ordinary trace cases

Use $A,P,T,Q$ and $\sigma$ as in the
[ordinary trace test](thirtytwo.md#hiding-classes-on-a-cycle),
counting an absent $M_{40}$ in $A$ and a present one in $Q$.
Write $\ell=\sigma-A$. The old case 5 imposes no trace
restriction. We may use the old cases 0 through 4 or make the
following refinements.

| Case | Necessary conditions within the case |
|---|---|
| 6 | $\ell\ge6,\ T\le2,\ Q\le3$ |
| 7 | $\ell\ge7,\ T\le3$ |
| 8 | $\ell\ge8$ |
| 9 | $\ell\ge5,\ A+Q\le\sigma-5$ |
| 10 | $\ell\ge5,\ A+Q\le\sigma-4,\ T\le4$ |
| 11 | $\ell\ge7,\ A+Q\le\sigma-4$ |

Replace case 4 by 6 through 8, keeping 0 through 3. Only
$\ell=6,7$ need checking. Cap $P,T,Q$ at eight, enough to
test any hiding of $\ell+1$ colors. Unless one of the retained
or new lines applies, `eight_traces` in [the checker](twentynine.py)
finds a choice of $\ell+1$ traces that fit by the old schedule
or the eight-trace lemma. This contradicts Schrijver.
In exception case 6 with six units no refinement is needed.
The three or more split exceptions give at least six inactive
colors, so $\ell\le5$ and case 4 drops out.

One may then replace case 3 by 9 through 11. Indeed its
conditions are $\ell\ge5,\ Q\le\ell-4$. Outside 9 and 11
we have $\ell=5,6$ and $Q=\ell-4$. Five triple traces together
with the $Q$ quadruple traces fit by the old schedule, again
giving $\ell+1$ hidden classes. This proves $T\le4$.

## Replay

Run `leancap-run python3 -B twentynine.py`. The
[1,042 rows](twentynine.txt) cover all 15 profiles. The least
margin at scale $10^6$ is **2,469,013**, with six unit marks,
exception and trace cases both 7, degree excess above six from
0 through 2, and 34 through 36 ordinary edges.

Use the [order-30 format](thirty.md#replay) with the eighteen
deletion prices inserted just after the first 58 prices, in
collection order and then in [table order](deletion-prices.md#theorem).
The three cycle discounts apply to the original inequalities
in cases 0 through 4. In cases 6 through 11 the first charges
$A$, the second $T$ and the third $Q$ in case 6 or $A+Q$
in cases 9 through 11. An unused discount must vanish.

The first eight integers are $z,d$, the exception case, the
trace case, the interval for degree excess and the interval for
edge count. For every integer excess from 0 to $10b$ the rows
partition the edge counts from 0 to $5b$, allowing different
partitions at different excesses. Every class contributes at
most five edges. The verification of each row and each deletion
maximum uses integers. Upper bills round up, requirements round
down and every requirement exceeds $b$ times the largest bill.
