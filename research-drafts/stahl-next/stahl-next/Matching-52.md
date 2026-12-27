# Twelvefold covers and the three splittings of four points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An abstract covering theorem

Let $D$ be a multiset of five-sets on twelve points. If at least
twelve members, with multiplicity, contain no edge of each
prescribed perfect matching, then
$$
                              |D|\ge52.
$$
This is sharp by the [cycle construction](Cycle-Cover.md#construction).
It is independent of any coloring hypothesis. The key is to
couple the conditional counts for **all three ways of pairing
four points**. Each second-edge count has a residue constraint.
Taking all three together can force at least four more than the
least value of the correct residue.

## Two conditional means

Write $L=|D|$, $d_i$ for the number of occurrences of $i$, and
$c_S$ for the number of members containing $S$. We abbreviate
subscripts such as $\{i,j\}$ by $ij$. Let
$$
 T_{ij}=L+2(d_i+d_j)-5c_{ij},\qquad B_{ij,kl}=2m_1+5m_2
$$
where $m_a$ counts sites containing neither edge and meeting
the four points in $a$ places. The means retained given $ij$
and given $ij,kl$ are $8T_{ij}/63$ and $4B_{ij,kl}/35$ by
[the matching counts](Matching-44.md#the-first-edge). Thus
$T_{ij}\ge95$ and $B_{ij,kl}\ge105$. Restoring a random partner
of a fixed point at each step gives
$$
 \sum_{j\ne i}T_{ij}=21L,\qquad
 \sum_{l\notin\{i,j,k\}} B_{ij,kl}=10T_{ij}.                   \tag{1}
$$

In fact **$T_{ij}\ge96$**. Fix a first edge with value 95.
The slacks $B_{ij,kl}-105$ have row sum five. By the
[second congruence](Matching-44.md#two-nested-congruences)
$$
 B_{ij,kl}\equiv u_k+u_l\pmod4,\qquad
 u_k=d_i+d_j-2c_{ij}+2d_k+c_{ik}+c_{jk}.
$$
A parity class of $u$ of size at least five spends at least four
per row on odd slacks within it. All those slacks are one, since
three instead would already cost six. Thus the $u$ values in
the class agree modulo four and are odd, since their pair sums
are $106$ modulo four. This rules out a split into equal classes.
The larger class then has size six by the budget. Its cross
slacks are zero, so the other four $u$ values all agree and
are even. Their three internal slacks per row cost at least
three each, impossible.

## A common quantity on four points

For $S=\{i,j,k,l\}$ put
$$
 D_S=\sum_{\substack{P\subset S\\|P|=2}}c_P-2L
          -4\sum_{\substack{A\subset S\\|A|=3}}c_A+12c_S.
$$
Then for **each** splitting
$$
                        B_{ij,kl}=T_{ij}+T_{kl}+D_S .          \tag{2}
$$
Indeed a member meeting $S$ in $a$ points and containing $h$
of the two edges contributes
$2a-5h+\binom a2-4\binom a3+12\binom a4$ to the right.
This gives two and five for the two allowed nonzero types
and zero otherwise. Equation (1) gives, for every triple,
$$
 \sum_{l\notin\{i,j,k\}}D_{\{i,j,k,l\}}
                    =T_{ij}+T_{ik}+T_{jk}-21L.                 \tag{3}
$$
On a four-set, $D_S$ must be at least
$105-\min(T_{ij}+T_{kl})$ over its three splittings and congruent
to $\sum_{P\subset S,\ |P|=2}c_P-2L$ modulo four.
Use the smallest integer satisfying both as a lower bound for
each term on the left of (3).

## The finite count

It suffices to rule out $L=51$, since one may add arbitrary
members. Here is the [whole checker](matching52.cpp).

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra matching52.cpp -o /tmp/matching52
leancap-run /tmp/matching52
~~~

* Sort the twelve degrees modulo ten, with total congruent to
  $5L$. Start each $T_{ij}$ at the least integer at least 96
  congruent to $L+2(d_i+d_j)$ modulo five. The row budgets in
  (1) leave 114 lists. Lifting a degree by ten changes affected
  $c_{ij}$ by four, so the residues needed in the proof are
  known once the $T$ values are known.
* Complete the symmetric array of $T$ by increments in units of
  five. Use the remaining row sums as degrees. In each row,
  among consecutive later indices with identical degree residues
  and identical earlier columns, choose the increments in
  nonincreasing order. Permuting these later points preserves
  everything fixed so far.
* Once the rows at both ends of a first edge are known, the
  $u$ residues are known. If $10T_{ij}-9\cdot105<27$, subtract
  from each of the ten row budgets for $B-105$ its nine least
  slack residues. The remainders must be nonnegative multiples
  of four. On division by four these must be degrees of a
  loopless multigraph, with even sum and no entry exceeding
  half the sum. Larger budgets are left untested.

There remain 22 tables, possibly with repetitions up to relabeling.
For each table take the minimum over all triples of the right side
of (3) minus the sum of the nine lower bounds on the left.
The **largest** of these minima is $-4$. This proves the theorem.
