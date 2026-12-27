# The period of the matching cover problem

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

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
| [$1+16t$](Small-Covers.md#floors-and-small-tables) | $6+66t$ |
| [$2+16t$](Small-Covers.md#floors-and-small-tables) | $10+66t$ |
| $3+16t$ | $16+66t$ |
| [$4+16t$](Small-Covers.md#floors-and-small-tables) | $18+66t$ |
| $5+16t$ | $24+66t$ |
| [$6+16t$](Low-Excess.md#results) | $28+66t$ |
| [$7+16t$](Seven-Cover.md#the-result) | $32+66t$ |
| [$8+16t$](Small-Covers.md#results) | $34+66t$ |
| [$9+16t$](Small-Covers.md#floors-and-small-tables) | $40+66t$ |
| $10+16t$ | $44+66t$ |
| $11+16t$ | $49+66t$ |
| $12+16t$ | $52+66t$ |
| $13+16t$ | $57+66t$ |
| [$14+16t$](Low-Excess.md#results) | $61+66t$ |
| [$15+16t$](#fifteen-is-exact) | $65+66t$ |

At one, two, four and eight the [ordinary lower bounds](Small-Covers.md#results)
at the initial term improve by one to $7,11,19,35$ respectively.
At eight the signed bound is exact for all $t$ and the ordinary
bound $34+66t$ is exact for $t\ge2$. The [signed and eventual
ordinary values](Signed-Profiles.md#the-signed-optima) are now
exact on twelve classes.

The rows for [twelve](Cycle-Cover.md#the-exact-progression) and
[fifteen](#fifteen-is-exact) are equalities for every $t$,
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

## Six and fourteen

For any integer $a$ the signed optimum satisfies
$$
                     Z_A(6+8a)\ge 27+33a.
$$
This step of eight concerns necessary conditions. It does not
assume an integral realization of a constant eight.

Put $h=6+8a$ and pad the total weight to $L=26+33a$.
Write $T,B$ for the [first and second counts](Matching-52.md#two-conditional-means).
On prescribing two disjoint edges, the sum of the nonnegative
excesses over $h$ is $J=12B-105h\equiv6\pmod{12}$.
The [single-matching cancellation](Matching-44.md#a-cancellation-on-eight-points)
excludes $J=6$ here too. Indeed, through any third edge the
sum is divisible by six since $h$ is even. If $J=6$, every
edge of any positive matching would belong to every positive
matching. This would concentrate the excess on one matching,
which violates the alternating sum over the bijections across
a split it crosses. Therefore
$$
          B\ge54+70a,\qquad T\ge\lceil 9(54+70a)/10\rceil=49+63a.
$$

The nonnegative slacks $r_{ij}=T_{ij}-(49+63a)$ have row sum
$21L-11(49+63a)=7$. Moreover
$$
 r_{ij}\equiv s_i+s_j\pmod5,\qquad s_i=1+2d_i\pmod5
$$
by the degree formula. Each row has at least four zero entries.
If a nonzero residue $s$ occurs, both $s$ and $-s$ must occur
at least four times. Within these classes the least positive
residues of the slacks are $2s$ and $-2s$ modulo five. One is
at least three, giving at least nine in a row, impossible.
Thus all residues are zero, contrary to row sum seven.

In particular **any 59 sites admit a matching retaining at most
thirteen**. This applies to the deficit multiset before any
use of the intersecting families. The [two small excess
profiles](Low-Excess.md#two-small-excess-profiles) improve
the same cutoff to **sixty** and give $Z_A(6)=28$.

## Fifteen is exact

For any integer $a$,
$$
                     Z_A(7+8a)\ge 32+33a.
$$
Here the [sevenfold proof](Seven-Cover.md#the-result) transfers
in full. Suppose $h=7+8a$ and pad to $L=31+33a$. Use the shifted
tables $T'=T-63a$ and $B'=B-70a$. On each eight-point remainder
the total excess $12B-105h=12B'-735$ and the congruence of
each third-edge sum modulo six are unchanged. The
[partition of 28 edges](Seven-Cover.md#twenty-eight-is-not-a-multiple-of-six)
therefore gives $B'\ge64$. The row sums of $B'$ are $10T'$,
so $T'\ge58$. At equality the slacks over 64 have row sum four,
and the shift of $B$ is even. Hence the
[parity argument](Seven-Cover.md#what-a-minimum-first-count-forces)
gives constant parity of $T'_{ik}+T'_{jk}$ off $ij$ when
$T'_{ij}=58$.

The rows of $T'$ sum to $21\cdot31$ and
$T'_{ij}\equiv31+2(d_i+d_j)\pmod5$ since $33-63=-30$.
The degree residues still sum to zero modulo five. These are
exactly the hypotheses of the [two-list contradiction](Seven-Cover.md#two-degree-lists).
The argument uses no other property of the shifted tables.

Take $a=1+2t$. Omitting one block from $t+1$ copies of the
Witt design loses at most one on every matching. Thus
$$
                  N(15+16t)=Z_A(15+16t)=65+66t\quad(t\ge0).
$$
For the signed optimum the same formula holds for every integer
$t$ by translation.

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
$N(h)\ge Z_A(h)$, this gives the rows at three, five and
ten through thirteen. The other rows follow above, in the
[small-demand calculation](Small-Covers.md#floors-and-small-tables)
and in the [sevenfold proof](Seven-Cover.md#the-result).

The [four profiles](Signed-Profiles.md#four-profiles) settle
eight more signed classes by addition with the [new bound
at six](Low-Excess.md#results). Four signed optima
[remain open](Signed-Profiles.md#remaining-signed-questions),
as do several ordinary onsets.
