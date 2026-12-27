# Recovering every matching count from the first two conditional means

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A bound for thirteenfold covers

For every $t\ge0$, meeting every perfect matching of twelve
points in at least $13+16t$ transversals of size five requires
at least **$57+66t$ occurrences**. This holds even for signed
integer multiplicities. A transversal here contains no matched
pair. By [translation with the small Witt design](Witt-Period.md#why-the-bounds-repeat-from-the-first-term)
it suffices to exclude total $L=56$ at thirteen. A smaller
total can be padded.

## Reconstruction on twelve points

For any list of five-sets, let $R(M)$ be its retained count on
a matching $M$. Use the [first-edge quantity](Matching-52.md#two-conditional-means)
$T_e$ and the [common four-set quantity](Matching-52.md#a-common-quantity-on-four-points)
$D_U=B_{e,f}-T_e-T_f$ for $U=e\cup f$. Then
$$
 60R(M)=96L+4\sum_{e\in M}T_e
          +5\sum_{\{e,f\}\subset M}D_{e\cup f}.                 \tag{1}
$$
This holds for arbitrary real weights, with the second sum over
the fifteen unordered pairs of distinct edges. Check a single
site containing $a$ matched pairs. It has $5-2a$ single points
and $1+a$ empty pairs. A union of two matched pairs meeting it
in $q$ points contributes
$\binom q2-2-4\binom q3+12\binom q4$ to the second sum.
Hence the three cases give

| $a$ | $\sum T_e$ | $\sum D_{e\cup f}$ | Right side of (1) |
|---:|---:|---:|---:|
| 0 | 16 | $-20$ | 60 |
| 1 | 11 | $-28$ | 0 |
| 2 | 6 | $-24$ | 0 |

In particular, **divisibility by 60** is a further test on
integral tables after all their row and triple identities hold.

## The two remaining tables

Suppose $L=56$ and all $R(M)\ge13$. Through two prescribed
disjoint edges, the total excess over thirteen is
$12B_{e,f}-105\cdot13$. On prescribing a third edge the total
excess over its fifteen completions is three modulo six, by
[the six-point count](Eight-Remainder.md#the-local-excess).
Summing over seven choices of partner at any remaining point
gives $12B_{e,f}-105\cdot13\ge21$. Thus
$$
                  B_{e,f}\ge116,\qquad T_e\ge105.
$$

Apply [the degree, row and triple enumeration](Matching-52.md#the-finite-count)
with these floors and $L=56$. In detail, sort degree residues
$d_i$ modulo ten with sum $5L$ modulo ten. Fill the symmetric
off-diagonal $T$ table with row sums $21L$, starting at the
least entries at least 105 congruent to $L+2(d_i+d_j)$ modulo
five and adding multiples of five. Impose the residual degree
test for $B-116$ when its row sum $10T_{ij}-9\cdot116$ is below
27. On each four-set use the least $D$ congruent to the sum of
its six pair counts minus $2L$ modulo four and at least
$116-\min(T_e+T_f)$ over all three splittings. Reject when
these lower bounds exceed the prescribed sum at any triple.

The [integer checker](matching49.cpp) gives 1,240 degree lists,
110 completed tables and two tables passing the triple bounds.
In both, all degree residues are equal and divisible by five.
The entries of $T$ are 106 except on a perfect matching $P$,
where they are 116.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra -DCOVER_13 matching49.cpp -o /tmp/cover13
leancap-run /tmp/cover13
~~~

## The alternating cycles

Write the actual degrees as $5u_i$ with all $u_i$ of the same
parity. Then
$$
 c_{ij}=2u_i+2u_j-10-2[ij\in P].
$$
For a four-set $U$ write $r$ for the number of $P$-edges in
it. Some splitting avoids $P$, so $D_U\ge116-2\cdot106=-96$.
The six pair counts give $D_U\equiv2r\pmod4$. Consequently
$$
                         D_U\ge -96+2[r=1].
$$
These lower bounds are exact. At a triple containing no $P$-edge
three extensions have $r=1$, giving sum $-858$. At a triple
containing a $P$-edge eight extensions have $r=1$, giving
$-848$. Both agree with the required sum of the three $T$
entries minus $21L$.

Choose $M$ alternating with $P$ on one cycle of length four
and one of length eight. There are no common edges. Exactly
four unions of two $M$-edges contain one $P$-edge, from adjacent
$M$-edges around the eight-cycle. The four-cycle itself gives
a union with two. Equation (1) now reads
$$
 60R(M)=96\cdot56+4\cdot636+5(-1440+8)=760.
$$
This would give $R(M)=38/3$, impossible for integer multiplicities.
