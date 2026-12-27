# A sevenfold cover from two parity tests

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

On twelve points assign arbitrary **signed integer weights**
to the five-sets, with total $L$. A perfect matching retains
the weight on the sites containing no matched pair. If every
matching retains at least $7+16t$, then
$$
                              L\ge32+66t                        \tag{1}
$$
for every integer $t$. In particular, [the 23 required cube
marks](Curl-Projection.md#the-unconditional-graph-bound)
force **at least 98 distinct vertices** for any odd graph of
disjoint five-sets in the four-face matrix kernel.

Translate by the [Witt design](Witt-Period.md#the-exact-density-obstruction),
whose 66 sites give constant count 16. It suffices to prove
(1) for $t=0$. Pad any smaller example to total 31 by increasing
weights. We keep the notation $d_i,c_{ij},T_{ij},B_{ij,kl}$ of
[the conditional counts](Matching-52.md#two-conditional-means).

## Twenty-eight is not a multiple of six

Fix two disjoint edges and let $B$ be their second count.
On the 105 matchings of the remaining eight points write $x$
for the retained count less seven. It is nonnegative integral and
its sum is $12B-735$. For each further edge $e$ the sum $h_e$
through that edge satisfies $h_e\equiv3\pmod6$ since each
site survives a multiple of six times on the remaining six
points. Thus $h_e\ge3$. Summing over the seven partners of
one fixed point gives $12B-735\ge21$, or $B\ge63$.

In fact $B\ge64$. At equality in the preceding sum every
$h_e=3$, by varying the fixed point. Write $g_{ef}$ for
the sum through disjoint edges $e,f$ on the eight points.
For each $e$ there is **exactly one** disjoint $f$ with
$g_{ef}=3$, by the [six-point identity](Eight-Remainder.md#when-a-third-edge-leaves-just-three-units).
Also $g_{ef}$ is the same for the three splittings of any
four-set by [the splitting identity](Eight-Remainder.md#comparing-three-splittings),
since all $h_e$ are equal. Both identities use only the
indicator span, integrality and nonnegativity of the excess,
and so apply to signed site weights after subtracting seven.

Consequently every edge lies in a unique four-set whose
splittings have value three. Its six edges must all belong
to that same four-set in this assignment. This partitions
28 edges into groups of six, impossible. This argument also
rules out the degree-zero case in the eight-point calculation
for any odd demand whenever the local excess totals 21.

## What a minimum first count forces

Since $\sum_l B_{ij,kl}=10T_{ij}$ over the nine choices of
$l$ off $i,j,k$, we have $T_{ij}\ge58$. At $T_{ij}=58$
each row of $B_{ij,kl}-64$ has sum four. Hence
$$
           T_{ik}+T_{jk}\quad(k\notin\{i,j\})
                    \quad\hbox{has constant parity}.            \tag{2}
$$
Indeed the [second congruence](Matching-44.md#two-nested-congruences)
gives
$$
 B_{ij,kl}\equiv u_k+u_l\pmod4,\qquad
 u_k=d_i+d_j-2c_{ij}+2d_k+c_{ik}+c_{jk}.
$$
If the ten $u_k$ have both parities, a row in the smaller
class has at least five odd slacks. Thus $c_{ik}+c_{jk}$
has constant parity. Use $T_{ik}=L+2(d_i+d_k)-5c_{ik}$
to obtain (2).

## Two degree lists

Each row of $T$ sums to $21\cdot31=651$, leaving
$651-11\cdot58=13$ above the floor. Put $a_i=d_i\bmod5$.
The least possible excess in entry $ij$ is
$(31+2a_i+2a_j-58)\bmod5$ in $\{0,1,2,3,4\}$. Since
$\sum_i d_i=5L$, the only sorted lists fitting the row
budgets are
$$
                        1^3 3^9,\qquad 2^9 4^3.
$$
Here is the entire check over $\binom{16}4$ lists.

~~~python
from itertools import combinations_with_replacement
lists = []
for a in combinations_with_replacement(range(5),12):
    if sum(a) % 5:
        continue
    if all(sum((31+2*r+2*s-58) % 5 for j,s in enumerate(a)
               if i != j) <= 13 for i,r in enumerate(a)):
        lists.append(a)
assert lists == [(1,)*3+(3,)*9, (2,)*9+(4,)*3]
~~~

In the first case the least entries within the small class,
across and within the large class are $60,59,58$. All remaining
increments in units of five form a loopless multigraph of
degree two on the nine points of the large class. It has a
simple edge $ik$ of multiplicity one, since double edges alone
would pair the nine points. Choose another point $j$ in that
class adjacent to neither $i$ nor $k$ in the multigraph. Then
$T_{ij}=58$ and $T_{ik}+T_{jk}$ is odd, whereas taking a point
of the small class instead of $k$ gives an even sum.

In the second case the least entries within the large class,
across and within the small class are $59,58,62$. The increments
in units of five form a perfect matching. Some edge $ik$ is
internal to the large class. Take $j$ in the small class.
Then $T_{ij}=58$ and $T_{ik}+T_{jk}$ is even. Replacing $k$
by another large-class point outside $i,k$ and the partner
of $j$ gives an odd sum. Both cases contradict (2), proving (1).
