# Saving three or more colors on four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge2k$, give the points nonnegative integral weights of sum
$W$, and require $1+e(S)$ different colors at every $k$-set. Use
$b=n-a+W\ge0$ intersecting classes. Thus the saving relative to
$n-2k+2+W$ is $h=a-2k+2$. Count individual missing incidences
with multiplicity.

**At rank four, for every $h\ge3$, the sharp minimum loss is**
$$
 B_k(n,a)=
 \begin{cases}
 \binom ak & a\le n,\\
 \binom nk+(a-n)\binom{n-1}{k-1}& a>n .
 \end{cases}
$$
In particular the third saving costs exactly **126** at all orders
from nine, and the fourth **210** from ten. One may add $q-1$ to
each weight to obtain the same statement for fold $4q-3$ with marks.

The same formula holds at rank three for every $h\ge2$, at rank
five for $a\ge23$, and in arbitrary rank $k\ge5$ for
$$
 a\ge1+\frac{k^2(k-1)}{4(1-(2/3)^k)} .
$$
[Weighted pairs](Diagonal-Loss.md#all-savings-on-pairs) satisfy the
formula from $h=1$. For the last residue the saving is measured
from the predicted price, so the higher-rank statements assume no
open case of Stahl's conjecture.

For $a\le n$ attain the bound by taking a star for each unit of
weight and one more star at each point off a fixed $a$-set.
For $a\ge n$ take any $b$ of the weight stars. This case is sharp
by Erdős–Ko–Rado, each class having size at most $A=\binom{n-1}{k-1}$.

## One capacity test in every rank

Minimize the loss of a counterexample, then its order, then its
mass. A class with a common point could be filled to a star and
removed, consuming a mark there if possible and otherwise deleting
the center. The boundary $n=a$ was just settled, so these operations
still give counterexamples. Thus all classes are nonstars and we
can enlarge to maximality. Hilton–Milner gives size at most
$$
 H=A-\binom{n-k-1}{k-1}+1.
$$
Consequently a strict improvement requires
$$
 \binom nk-(n-a)H-\binom ak+W(A-H)<0.                      \tag{1}
$$
For fixed $n$ the unweighted expression is concave in $a$ and is
zero at $a=n$. Thus it suffices to obtain a nonnegative value at
the **first** $a$ claimed in a range. The exact checks below use
these starting values.

| $k$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $a$ | 6 | 12 | 23 | 41 | 67 | 102 | 149 | 208 |

For each column [the replay](multiple_loss.py) checks the finite
initial segment and all orders thereafter by nonnegative forward
differences of the polynomial through degree $k$ at the endpoint.
Only rank four below its column needs more work here.

For the general bound, the union of the $k$ families at a center
hitting one specified leaf has size at most $k\binom{n-2}{k-2}-1$,
since even two leaves overlap. Thus $H/A\le k(k-1)/(n-1)$.
Put $y=(a-1)/(n-1)\le a/n$. We have
$$
 \frac{\binom nk-\binom ak}{(n-a)A}
 \ge \frac{1+(a/n)+\cdots+(a/n)^{k-1}}k
 \ge \frac{1+y+\cdots+y^{k-1}}k.
$$
The first inequality uses $\binom ak/\binom nk\le(a/n)^k$.
On $[0,1]$ the maximum of $y/(1+y+\cdots+y^{k-1})$ occurs
in $[0,2/3]$, since the derivative has sign
$1-\sum_{i=2}^{k-1}(i-1)y^i$ and already the terms at two and
three sum to more than one at $2/3$. On $[0,2/3]$ bound
$y(1-y)/(1-y^k)$ by $1/(4(1-(2/3)^k))$. The stated condition
on $a$ now contradicts (1).

One cannot simply start the formula at $a=2k$ in every rank.
On $3k$ points split into $k$ triples, take the $k$ families
containing at least two points of their triple. They leave just
$3^k$ transversals. This is below $\binom{2k}k$ at $k=5$
(**243** in place of 252), and the discrepancy grows since
$\binom{2k+2}{k+1}/\binom{2k}k=4-2/(k+1)>3$ thereafter.
Adding weight stars and extra points with their own stars
preserves the saving and loss.

## Two safe tests on the pairs

Here and below $k=4$. These details specify which terms may be
charged together in marked problems. At order $n\ge13$ use the
[transversal-pair bounds](retained-pairs.md#theorem). A type $t$
from zero to four has $t$ pairs forming a star if nonempty.
Type five is a triangle. All extensions of each pair are forced
by maximality. For $t\le4$ put $L_n(t)=A-\binom{n-1-t}3$ and
$$
 (R_0,\ldots,R_4)=
 (13n-69,9n-52,\max(3N+1,4N-9),n-4,1),\qquad N=n-3 .
$$
Then $C_t=L_n(t)+R_t$ bounds class size and $R_t$ bounds the
number of members outside the forced part. For the triangle
take $C_5=C_3$, $R_5=0$. At $t=2$ this uses a slightly looser
bound than the cited theorem.

1. **Whole ground.** Demand less the allowance for losses cannot
   exceed $\sum C_t$. Separately, on the graph of **all** pairs,
   the number of independent four-sets cannot exceed $\sum R_t$
   plus the allowance. Use the [two independent-set bounds](../stahl-four/core.tex)
   implemented in [lower](four.py), splitting a triangle into
   stars of sizes two and one. Only one incidence of an independent
   site is charged in this second test.
2. **Ordinary ground.** Let $u$ be the number of points of weight
   zero. Charge 100 per independent four-set on these points and
   $x\in[0,100]$ per required incidence outside them. A type with
   $v$ pairs on these points can supply at most
   $100R_t+x(L_n(t)-L_u(v))$ for $t\le4$. Indeed the forced
   ordinary members receive no payment. A triangle is bounded by
   the type-three bill at the same $v$ since at least $L_u(v)$
   of its members are forced there. Allow all $v\le t$.
   Subtract 100 per allowed loss from the requirement.

For the second test add $p$ times the number of ordinary edges to
the requirement and $pv$ to each class bill, $p\ge0$. For fixed
$x,p$ minimize the requirement on balanced unions of cliques by
[cloning](../stahl-four/pair-prices.tex). As in
[the price calculation](radius_core.py), intersect the strict
rational inequalities asserting that every such requirement exceeds
$b$ times each bill. A nonempty intersection rules out the profile.
Use $x=0,5,\ldots,100$ and try every possible positive support size
if $W>0$. At positive mass **never use zero as the support size**.
Marked nonindependent sites can receive extra incidences from forced
pairs, a payment that would be lost if all points were treated as
ordinary while retaining the extra demands.

## The last three savings cases

For $a=9,10,11$ use (1), starting forward differences at 37.
Below 13 use just (1), otherwise use both tests above. With
$\binom a4-1$ losses the only remaining rows have $a=9$.

| $n$ | $W$ | Number of classes | Minimum number of Hilton–Milner classes |
| --- | --- | --- | --- |
| 12 | 0 | 3 | 0 |
| 13 | 1 | 5 | 5 |
| 14 | 1 | 6 | 4 |
| 15 | 1 | 7 | 4 |
| 16 | 1 | 8 | 4 |

Two Hilton–Milner classes at an ordinary point are impossible.
Delete them and the point at a cost of at most two additional
losses, then restore one class. If at least 126 losses remain
before restoration, two distinct deficient sets meet, since
pairwise disjoint sets have total demand at most $\lfloor n/4\rfloor+1$.
One class saves at least two incidences, contradicting minimality.
Otherwise any restoration suffices. At a unit mark there is also
at most one such class. Indeed every neighbor of its exception
formed by inserting the mark has at least one loss by the
[one-exception inclusion](center-loss.md#a-forced-loss-at-each-neighbor).
The proof uses just minimality and applies to this saving unchanged.
Deleting two classes and the mark would therefore reduce total loss
by at least two.

Delete all ordinary Hilton–Milner centers with their classes,
stopping if nine points remain. Write $m$ for the remaining order.
Each deletion costs at most one incidence. At $m=9$ there are
exactly $W$ remaining classes. For $W=1$ the restriction has size
at most 53 by [preservation of diversity](nonstar-ten.md#restriction-while-preserving-diversity)
and Hilton–Milner. We count the sets of the core and the sets
consisting of one deleted center and a core triple.

* With no mark, the core needs 126 payments. Each deleted class
  can help beyond its own star at just one exception, but misses
  at least one counted set of its own star since at least five
  core points avoid its exception.
* With one mark, the core needs 182 payments. Write $F$ for the
  remaining class on it. If $|F|\le45$ even all seven possible
  exceptions give at most 52 payments. Otherwise among any five
  core points some triple misses a member of $F$. Indeed if all
  triples hit every member, each member takes at least three points there,
  giving at most $\binom53\cdot4+\binom54=45$. For each deleted
  center choose such a triple outside its exception. The center
  with this triple cannot use the remaining class, or its own.
  These further distinct losses or payments from exceptions offset
  every possible exceptional contribution to the core. This leaves
  at least $182-53=129$ losses.

Thus $m\ge10$. If a marked Hilton–Milner class remains, replace it
by the full star and consume the mark, costing at most one more.
Write $w=0$ or 1 for the remaining weight. The $m-9+w$ remaining
classes have diversity at least two before restriction. Their
restrictions have size at most $K=3\binom{m-3}2+m-3$ by the
[retained-pair theorem](retained-pairs.md#theorem), since no four
transversal pairs are possible. Their total shortfall from $K$ plus
the waste above demand is at most
$$
 125+17-m+(m-9+w)K-\binom m4-w\binom{m-1}3 .
$$
This is negative except at $w=0$ and $m=14,15,16$, where it is
respectively 7, 22, 35. Each is below $\binom{m-7}2$, so every
class has three retained pairs. Any two such classes share at
least nine forced sites. If their pairs have disjoint supports,
take one edge of each in nine ways. Otherwise two edges meet
and even a specified triple extends in at least $m-3$ ways.
Each class after the first therefore wastes at least nine
memberships, exceeding the budget since $9(m-10)$ is already
larger. This finishes the proof.

Run `python3 -B multiple_loss.py` here. It uses only integer
arithmetic and rational comparisons. The argument does not require
the sharp one- or two-saving theorems.
