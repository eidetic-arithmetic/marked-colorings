# Re-pairing all six coordinates at once

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A cutoff at twenty

For **every** multiset of at most 89 five-sets on twelve points
some perfect matching retains at most 20 occurrences. To retain
a set means that no matched pair lies in it. This removes the
case of 21 retained misses from the search for a counterexample
to the [unmarked 90 bound](Odd-Split.md#a-sharp-loss-on-a-single-layer).
The plain average at size 89 is $712/33>21$.

Suppose instead that all matchings retain at least 21. Pad to
$L=89$. In the notation of the [two conditional counts](Matching-52.md#two-conditional-means)
fix disjoint edges $e,f$. The sum in excess of 21 over their
105 completions is $12B_{ef}-105\cdot21$. For each third edge
the corresponding sum over fifteen completions is congruent
to three modulo six, by [the count on six points](Eight-Remainder.md#the-local-excess).
It is nonnegative, hence at least three. Summing over all seven
partners of a remaining point gives
$$
 12B_{ef}-105\cdot21\ge21,\qquad
 B_{ef}\ge186,\qquad T_e\ge\lceil 9\cdot186/10\rceil=168 .
$$

Apply exactly the [enumeration of the first two edge counts](Eight-Remainder.md#finding-a-first-edge)
with these bounds and $L=89$. In particular the second-edge
slack at a first edge has row sum $10T_e-9\cdot186$, and
the lower bound on $D_U$ before taking the least allowed residue
is $186-\min_{e\cup f=U}(T_e+T_f)$. No search for a special
first edge is needed. The [checker](matching49.cpp) gives
1,232 degree lists, 21 completed tables and **$-8$** for the
largest minimum triple slack. Every table therefore violates a
triple sum. To replay, with assertions enabled, use

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -DCOVER_21 matching49.cpp -o /tmp/cover21
leancap-run /tmp/cover21
~~~

## A cutoff at eighteen

Every multiset of at most **81** five-sets on twelve points
has a matching retaining **at most 18**. Suppose instead that
all matchings retain at least nineteen and pad to $L=81$.
Fix two edges and now put $x$ equal to the number retained
minus nineteen. For each third edge $g$ we have
$h_g=3+6z_g$ with $z_g\ge0$, since
$15\cdot19$ and $15\cdot11$ agree modulo six. Hence
$12B_{ef}-105\cdot19\ge21$, giving $B_{ef}\ge168$.

At equality the total excess is 21. Every $z_e$ on the
remaining eight points is then zero. This is exactly the
[impossible degree-zero case](Eight-Remainder.md#the-eight-point-check).
Indeed the six-point identity, splitting identity, complementary
symmetry and recovery formula there use only nonnegative
integrality, membership in the same indicator span and
$h_e=3+6z_e$. Subtracting a different constant preserves the
span. Therefore $B_{ef}\ge169$ and $T_e\ge153$.

For $L=81$ with these two lower bounds the degree enumeration
leaves 342 lists and **zero** tables after the row tests.
Replay as above, replacing `-DCOVER_21` by `-DCOVER_19` and also
run the [degree-zero check](Eight-Remainder.md#replay).
The same charge range thus suffices for a target of 82 if one
can strengthen the tests outside the cube.

## The signed counts

Let $D$ now be **any** multiset of five-sets of total size $L$.
Take a matching $M$ minimizing the number $m$ retained. Label
the six pairs by coordinates and their ends by $+1,-1$.
Let $A,B$ be the numbers containing respectively one and two
full pairs of $M$, so $L=m+A+B$. Here $B$ is a count of
occurrences, separate from the conditional counts above.

For any submultiset $F$ of the $m$ retained occurrences write
$c=|F|$. For a pair $i,j$ of coordinates define

* $w_{ij}$ as the sum, over members selecting both coordinates,
  of the product of their two selected signs,
* $q_{ij}$ as the sum, over members omitting $i$ or $j$, of the
  product of their four signs outside the pair.

Put $W(F)=\sum |w_{ij}|$. For each of the fifteen partitions
$G$ of the six coordinates into three pairs, write $a,b,d$
for their three $q$ values and set
$$
 \sigma_G=\max_{\alpha\beta\gamma=1}
             (-\alpha a-\beta b-\gamma d)
          =\max\{|b+d|-a,\ |b-d|+a\},\qquad S(F)=\sum_G\sigma_G ,
$$
where the three variables are signs. Then, with $r=m-c$,
$$
 \begin{aligned}
       24L &\ge 99c+3W(F)+S(F)+54r,\\
       12A+54r &\le 24L-69c-S(F).
 \end{aligned}                                                   \tag{1}
$$
In particular a list of known losses on a minimizing cube
already bounds both the number still unknown there and the
number containing exactly one of its matched pairs.

## Proof by two opposite choices

First take all $m$ retained occurrences. Re-pairing coordinates
$i,j$ allows either class of the sign product on these two
coordinates to be removed. At least the size of the larger
class must enter. Each $A$ occurrence enters for two choices of
coordinate pair, by coupling its full pair with either of its
empty pairs. No $B$ occurrence enters. Summing as in
[the single switch](Cube-Extension.md#re-pairing-two-coordinates),
each retained occurrence selects ten pairs of coordinates, so
$$
                         4A\ge10m+W.                            \tag{2}
$$

Fix $G$ and re-pair the four points in each block across its
two coordinates. Specify signs $t_1,t_2,t_3$ so two selected
ends from distinct coordinates of a block survive precisely
when their product equals the specified sign. Average this
choice and its simultaneous opposite.

An originally retained occurrence selects two ends in each
of two blocks $j,k$ and one in the third block $i$. The chance
of survival is $(1+t_jt_k p)/4$, where $p$ is the product of
the four signs in $j,k$. Thus the minimum average contribution
from the original $m$ is $(m-\sigma_G)/4$. Indeed the three
products $t_jt_k$ run over exactly the sign triples of product
one. The other occurrences contribute as follows for **any**
of the choices.

* An $A$ occurrence can survive only if its full coordinate
  is paired with an empty one. This happens in $2\cdot3=6$
  partitions. The remaining three single ends and one empty
  coordinate leave one sign test, passed with probability $1/2$.
* A $B$ occurrence must couple both full coordinates to empty
  ones. There are $3\cdot2=6$ such partitions, with survival
  certain.

Every new matching retains at least $m$. Sum the minimized
averages over all fifteen $G$ and multiply by four. This gives
$$
        12A+24B\ge45m+S,\qquad
        24L\ge69m+12A+S\ge99m+3W+S,                            \tag{3}
$$
where the last step is (2).

Each additional retained occurrence changes $W$ by at most
ten. It affects just one $q$ per partition by one, hence
changes $S$ by at most fifteen. Substituting $m=c+r$ in both
bounds in (3) and allowing these changes proves (1).

## Combining with forced outside losses

Suppose $L\le H$ in the three-family problem. The first line
of (1) caps the unknown retained count $r$ by
$$
        h=\left\lfloor(24H-99c-3W(F)-S(F))/54\right\rfloor
$$
and a negative cap excludes the case. Use also any smaller
valid cap, for example $20-c$ when $H=89$.

Take just the [isolated and paired pieces](Cube-Extension.md#packing-forced-losses-among-the-600-other-sites),
with total count $p$ and union $U$. Every one of their sites
is disjoint from a retained witness. Thus it contains exactly
one full pair, since the witness meets five of the six pairs.
Let $b$ be the additional lower bound from the
[unpaid single switches](Cube-Extension.md#re-pairing-two-coordinates),
counting even failed pieces as possible payments there.
Those additional losses also contain exactly one full pair.

For each witness $e$ let $d_e$ count sites of $U$ disjoint
from it. If $R$ is the set of further omitted witnesses, then
$|R|\le r$ and $A\ge p+b-\sum_{e\in R}d_e$. Consequently
$$
 12(p+b)-\sum_{\text{largest }h}(12d_e-54)_+
     \ \le\ 12A+54r\ \le\ 24H-69c-S(F).                        \tag{4}
$$
Pad the sum by zeros as needed. Using $d_e\le10$ one may
first try $66h$ in place of this sum. For $H=78$ any minimum
has $m\le18$ by averaging. In that range (1) and (4) can be
used before branching on the [individual omitted witnesses](Seventeen-On-Cube.md#multiple-witnesses).

## Changing the order of the packing

The greedy packing depends on the order of the sites. When
no lower bound or witness branch has closed a case, the
[charge-18 replay](cube_extension.cpp) can try another order
by permuting the six pairs and switching their ends. Both
operations relabel the twelve points and preserve the
minimizing matching. Transport each deleted witness by the
same map, then rebuild the blocked colors and signed sums.
A proof in any one of these orders applies to the original
case. On return restore both the labels and the deleted set.

The number of retries can be capped because exhaustion is
counted as unresolved. The replay requires zero unresolved
cases in a final assertion. Compile with `-DPROVE_79` for
this test. The first ordering by itself stopped at assignment
54,258,179, which closes in the first alternative order.
