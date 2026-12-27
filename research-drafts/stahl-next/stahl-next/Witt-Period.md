# The period of the matching cover problem

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Let $N(h)$ be the least number of five-sets on twelve points,
repetitions allowed, such that **every** perfect matching
retains at least $h$ occurrences. Retention means that no
matched pair is contained in the set. No coloring is assumed.

* $8N(h)-33h$ is nonnegative. It vanishes **exactly at multiples
  of sixteen**. It is nonincreasing on each class modulo sixteen.
* This excess eventually has **least period sixteen**. Its eventual
  values are the optima of sixteen signed covering problems
  after the same normalization.
* For $t\ge0$ the following are uniform lower bounds.

| $h$ | $N(h)$ at least |
|---|---:|
| $3+16t$ | $16+66t$ |
| $5+16t$ | $24+66t$ |
| [$7+16t$](Seven-Cover.md#the-result) | $32+66t$ |
| $10+16t$ | $44+66t$ |
| $11+16t$ | $49+66t$ |
| $12+16t$ | $52+66t$ |
| $13+16t$ | $57+66t$ |

The row for twelve is [an equality for every $t$](Cycle-Cover.md#the-exact-progression),
including with signed integer multiplicities.

In particular **any 81 occurrences admit a matching retaining
at most 18**, since $N(19)\ge82$. This allows the same ceiling
on actual cube losses as at total 78 in the
[extension problem](Simultaneous-Pairings.md#combining-with-forced-outside-losses).
These bounds on covers do not assert the existence of colorings
with those losses.

## The exact density obstruction

The uniform matching retains each set with probability
$192/\binom{12}5=8/33$. Thus meeting the average bound requires
a constant matching count $h=8q$ at size $L=33q$.
The following divisibility works even with **signed integer**
multiplicities. By the [conditional means](Matching-52.md#two-conditional-means)
and the [three splittings](Matching-52.md#a-common-quantity-on-four-points),
$$
 T_{ij}=63q,\quad B_{ij,kl}=70q,\quad D_X=-56q
$$
for all pairs, disjoint pairs and four-sets respectively.
The formula $5c_{ij}=L+2(d_i+d_j)-T_{ij}$ implies that
$d_i+d_j=0\bmod 5$ for every pair. Hence $d_i=5u_i$ and
$c_{ij}=2u_i+2u_j-6q$. Substitution in the four-set congruence
gives
$$
 0\equiv\sum_{P\in\binom X2}c_P-2L-D_X
   =6\sum_{i\in X}u_i-46q\pmod4.
$$
Every four-term sum of the $u_i$ has parity $q$. Exchange
one point. All $u_i$ have the same parity, so $q$ is even.

Conversely take the small Witt design on eleven points and
one spare point. For a self-contained construction take the
eleven translates modulo eleven of each of
$$
       01235,\quad01269,\quad01278,\quad01347,\quad01368,\quad01579.
$$
The [short check](witt_period.py) counts every four-set once and
every pair twelve times on the eleven points. In a matching five
edges avoid the spare. By inclusion-exclusion the number retained
is $66-5\cdot12+\binom52=16$. Addition of these blocks gives
$N(h+16)\le N(h)+66$ for every $h\ge0$. This proves the first
assertion and shows why no eventual period smaller than sixteen
can work.

## A general principle for covering with repetitions

Let $A$ be any finite nonnegative integer matrix with $v$ rows,
positive constant column sum $k$ and positive constant row sum
$r$. Minimize $\mathbf1^\top x$ subject to $Ax\ge h\mathbf1$
with $x$ nonnegative integral, and call the answer $N_A(h)$.
Let $Z_A(h)$ be the same minimum with **arbitrary integers**.
It exists since the objective is bounded below by $vh/k$ and
there are feasible integer vectors. Put
$$
 p=\min\{a>0:A z=a\mathbf1\text{ for some integral }z\}.
$$
Then for all sufficiently large $h$, $N_A(h)=Z_A(h)$. The least
eventual period of $kN_A(h)-vh$ is $p$.

Indeed $p$ generates the subgroup of exactly attainable signed
constant profiles, which contains $r$. Translating a signed
solution in either direction by $z$ proves
$Z_A(h+p)=Z_A(h)+vp/k$ for **all** integers $h$. Fix an optimum
in each of the $r$ residue classes. Adding enough copies of
$\mathbf1$ to each gives nonnegative optima arbitrarily far
along these classes and at every subsequent step of size $r$.
Finally the signed excess is zero exactly on multiples of $p$,
since equality in the sum of the inequalities forces equality
in each. This proves minimality.

For matching covers the rows are the matchings, the columns
are sites and $r=192$. The previous section computes $p=16$.
For other ranks this separates the question of finding the
period from the question of constructing small positive covers.

## Excluding nineteen on every matching

Use the same conditional counts at $h=19$. Padding with arbitrary
sites, it suffices to exclude $L=81$. At disjoint edges $e,f$
the sum of the 105 nonnegative excesses over nineteen is
$J=12B_{e,f}-105\cdot19$. On fixing one more edge, the sum on
its fifteen completions is three modulo six, by
[the six-point count](Eight-Remainder.md#the-local-excess).
Thus $J\ge21$, so $B\ge168$. Equality would give $J=21$,
exactly the zero-degree case of the
[eight-point check](Eight-Remainder.md#the-eight-point-check).
That exclusion uses only the nonnegative integral excess, its
membership in the span of the constant, edge and internal
four-set pairing indicators, and the third-edge sums three
modulo six. All hold here by the same inclusion-exclusion on
at most five residual points. Consequently
$$
          B\ge169,\qquad T\ge\lceil9\cdot169/10\rceil=153 .
$$

Run the [two-edge enumeration](matching49.cpp) with these floors.
The [degree and row procedure](Eight-Remainder.md#finding-a-first-edge)
starts with degrees modulo ten summing to $5\cdot81$ modulo ten.
Use $T_{ij}\equiv81+2(d_i+d_j)\bmod5$ and row totals $21\cdot81$.
At a completed edge $ij$ the second slacks have row total
$10T_{ij}-9\cdot169$. Whenever this is below 27, impose the
residues modulo four and the necessary residual degree test.
There are **342 degree lists and zero completed tables**.
No triple inequality or classification of survivors is needed.

~~~sh
python3 -B witt_period.py
g++ -std=c++17 -O3 -Wall -Wextra -DCOVER_19 matching49.cpp -o /tmp/cover19
leancap-run /tmp/cover19
~~~

## Why the bounds repeat from the first term

In fact the last exclusion proves $Z_A(19)\ge82$. Every step
uses positivity only for the excess **on matchings**. A signed
input has the same conditional mean identities, integral degrees,
residues and indicator span. Padding a smaller signed total by
positive sites is still valid. Exactly the same observation
applies to the following five arguments.

* [Twenty-one](Simultaneous-Pairings.md#a-cutoff-at-twenty) uses
  nonnegative conditional slacks and triple sums.
* [Ten](Matching-44.md#a-cancellation-on-eight-points) cancels
  each indicator separately. The row budgets concern excesses.
* [Eleven](Eight-Remainder.md#finding-a-first-edge) uses the
  six-, eight- and ten-point identities only on the excesses.
  In particular the bound of two in the final count concerns
  matching excesses, independent of site multiplicities.
* [Twelve](Matching-52.md#the-finite-count) uses only the two
  conditional means, the four-set identity and row budgets.
* [Thirteen](Thirteen-Cover.md#the-alternating-cycles) uses
  [reconstruction of a matching count](Thirteen-Cover.md#reconstruction-on-twelve-points)
  and its integrality after the row and triple tests.

Hence $Z_A(21),Z_A(10),Z_A(11),Z_A(12),Z_A(13)$ are at least
$90,44,49,52,57$ respectively. Translate these and the nineteen
bound in **both** directions by the Witt profile. Since
$N(h)\ge Z_A(h)$, this gives the whole table, including its
first two entries at three and five.

The next question is to find the sixteen signed optima. A
signed witness would determine an eventual constant immediately
once matched by a lower bound. Positivity would remain a separate
finite question about the onset of that constant.
