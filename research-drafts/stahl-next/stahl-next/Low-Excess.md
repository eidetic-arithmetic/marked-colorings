# Small even excess on the last eight points

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

## Results

Give the five-sets of twelve points signed integer weights.
A perfect matching retains the weight of all sets containing
no matched pair. Write $Z_A(h)$ for the least total weight
giving retained value at least $h$ everywhere. For every
integer $t$,
$$
 \begin{aligned}
 Z_A(6+16t)&=28+66t,\\
 61+66t&\le Z_A(14+16t)\le62+66t .
 \end{aligned}
$$
In particular **every multiset of at most sixty five-sets has
a matching retaining at most thirteen occurrences**, without
any coloring assumption.

By [Witt translation](Witt-Period.md#the-exact-density-obstruction)
take $t=0$. The upper bounds come from adding the
[signed profiles](Signed-Profiles.md#four-profiles) at two
and four, and at two, four and eight, respectively. For the
lower bounds pad to $L=27$ at $h=6$ or $L=60$ at $h=14$.
Write $x(M)$ for the retained value minus $h$. It is always
a nonnegative integer.

## Two small excess profiles

Fix two disjoint edges. On the remaining eight points let
$J$ be the sum of $x$ over their 105 matchings and $h_e,g_{ef}$
the sums through one and two further prescribed edges.
By the [local excess calculation](Eight-Remainder.md#the-local-excess),
$J=12B-105h$ for the [second count](Matching-52.md#two-conditional-means)
$B$, and every $h_e=6z_e$ with $z_e$ a nonnegative integer
since $h$ is even. The [single-matching cancellation](Matching-44.md#a-cancellation-on-eight-points)
excludes $J=6$. Thus $B\ge b$ with $b=54,124$ respectively.
Write $s=B-b$, so $J=18+12s$. We claim the following.

* At $s=0$, $x$ is twice the indicator of pairing two given
  groups of four internally. The $z$ values are one within
  the groups and zero across.
* At $s=1$, $x$ is twice the indicator of containing one given
  edge. The $z$ value there is five, on edges disjoint from
  it one, and on the others zero.

Indeed the weights $z$ have common degree $J/6$, equal to three
or five. By [comparison of three splittings](Eight-Remainder.md#comparing-three-splittings)
$$
 C_U=g_{ef}-z_e-z_f=C_{U^c}\qquad(U=e\cup f)
$$
is independent of the pairing of $U$. On a matching
$M=\{e,f,g,l\}$ the six-point identity gives
$$
        4x(M)=\sum_{p\in M}z_p+C_{e\cup f}+C_{e\cup g}+C_{e\cup l}.
$$
The constant term in the odd-demand version disappears since
$h_e/3=2z_e$.

Join $i,j$ in a graph when $z_{ij}=0$. Such an edge has
$g_{ij,kl}=0$ for every disjoint $kl$. If $ij,ik$ are both
zero, then $z_{jl}=z_{kl}$ for every $l$ off $i,j,k$, by
computing $C_{ijkl}$ in two ways. Also $z_{ji}=z_{ki}$.
Thus $j,k$ have identical **weights** to every vertex outside
the pair. This relation is transitive, since comparison on
three vertices forces all three internal weights equal.
Hence vertices joined by an even walk have this property.
Each connected component of the zero graph is complete or
complete bipartite. In a nonbipartite component every two
vertices are joined by an even walk. In a bipartite one the
same holds within each part. The internal weights of each
part are therefore constant as well.

At weighted degree three the zero graph has minimum degree
four. It is connected, so it must be $K_{4,4}$. Within each
part every weight is one. A positive matching must pair both
parts internally since it cannot contain a zero edge.
Through a given positive edge $e$ there are only three
possible matchings, all sharing the complementary edge in
its part. For any of the three the [six-point identity](Eight-Remainder.md#when-a-third-edge-leaves-just-three-units)
off $e$ reads $6+2x(M)=4x(M)+2$. This gives the first profile.

At weighted degree five the zero graph has minimum degree
two. If connected it must be complete bipartite with each
part size minus one dividing five. The parts have sizes two
and six. The weights are five on the single edge and one within
the six. All positive matchings contain the single edge.
On the other six points all edge sums are six, so
$18=4x(M)+10$ by the same identity. This gives the second
profile.

For a disconnected graph each component has at least three
vertices. Two cliques would have all cross weights equal,
requiring both sizes to divide five. For sizes three and five
the only remaining case is $K_3$ and $K_{2,3}$, with all
cross weights one. For sizes four and four, a bipartite
component must be $K_{2,2}$. Its vertices already have five
positive neighbors, so all these weights are one. The other
component cannot be a clique since that would give degree
four. It is a second $K_{2,2}$.

* For $K_{2,3}$ with parts $A,B$ and a separate clique $D$,
  a four-set of type $ABDD$ has $C_U=0$ from the two zeros.
  Its complement has type $ABBD$, giving $C_{U^c}=-1$
  by pairing a zero $AB$ with $BD$.
* For two copies of $K_{2,2}$ with parts $A,B$ and $C,D$,
  label the points in each part by its lower-case letter and
  its prime. Take the matching $(ac,a'd,bc',b'd')$. Pair
  $ac$ in turn with each other edge. The three four-set terms
  are $-1,-1,0$ using zero edges $cd,ab,ab'$ respectively.
  Thus $4x=2$, impossible.

This proves the classification.

## Testing the next edge on ten points

Fix just the first edge and use $T$ for its
[first count](Matching-52.md#two-conditional-means).
Index $s_e$ by the second edge $e$ on the remaining ten
points. Its row sum is $10T-9b$. The sum of $x$ through $e$
is $H_e=18+12s_e$. Write $6z_{ef}$ for the sum through
disjoint $e,f$ on these ten points. The
[ten-point splitting identity](Eight-Remainder.md#compatibility-on-ten-points)
says $8\cdot6z_{ef}-H_e-H_f$ is independent of the splitting
of $e\cup f$. Thus
$$
                     4z_{ef}-s_e-s_f                          \tag{1}
$$
is common to all three splittings.

At $s_e=0$ try each of the 35 unordered partitions into fours
on the other eight points, setting $z_{ef}$ to one inside
either part and zero across. At $s_e=1$ try each of the 28
possible distinguished edges, setting $z_{ef}$ to five there,
one on disjoint edges and zero elsewhere. For each choice
compute both other values $z_{pq}$ on every $e\cup f$ by (1).
Require nonnegative integrality and membership in $\{0,1\}$
if $\min(s_p,s_q)=0$ or $\{0,1,5\}$ if that minimum is one.
One edge $e$ without any choice rules out the table.

By the [second congruence](Matching-44.md#two-nested-congruences)
there are labels $v_i$ modulo four with $s_{ij}\equiv v_i+v_j$.
At a first edge $a,a'$ take
$$
 v_i=d_a+d_{a'}-2c_{aa'}+2d_i+c_{ai}+c_{a'i}-b/2\pmod4 .
$$
Adding two to every label preserves all pair sums. The
[ten-point checker](low_excess.py) gives the following
exclusions. Each digit is one label.

| Row sum | Labels | Test at $s_e$ | Tables | Survive |
|---:|---|---:|---:|---:|
| 4 | 0000000000 | 0 | 1 | 0 |
| 14 | 0000000011 | 1 | 2,242 | 0 |
| 14 | 0011111113 | 1 | 1 | 0 |
| 14 | 0011111333 | 1 | 7 | 0 |

Start each entry at the least nonnegative residue. Fill the
remaining row sums by increments of four, processing pairs
lexicographically. Consecutive later vertices with equal
labels and equal earlier columns may be permuted, so require
the increments to them to be nonincreasing.

Since $10T\ge9b$, the first candidate is $T=49,112$
respectively. Its row sum is four. The labels must all have
the same parity, as a smaller parity class would have to pay
at least five odd slacks per vertex. They cannot be odd,
since at least five equal odd labels would force four entries
of at least two in each of their rows. Two different even
labels would again require at least five positive entries on
a row. This leaves just the first line of the table, excluded
above. Hence $T\ge50,113$ respectively.

## Returning to twelve points

Use the [degree, row and triple enumeration](Thirteen-Cover.md#the-two-remaining-tables)
with these new floors. In detail, enumerate sorted point
degrees modulo ten with sum $5L$ modulo ten. Start each
$T_{ij}$ at the least allowed value congruent to
$L+2(d_i+d_j)$ modulo five and add multiples of five for
row sums $21L$. Sort increments only within classes with
the same degree residue and identical earlier columns. Check
the residual row degrees for the second-edge slacks when
$10T-9b<27$. For each four-set take the least
$D_U\ge b-\min(T_e+T_f)$ over its three splittings in the
[required residue](Matching-52.md#a-common-quantity-on-four-points).
Reject if these lower bounds violate a triple sum.

| $h$ | $L$ | $T$ floor | $B$ floor | Degree lists | Complete tables | Pass triples |
|---:|---:|---:|---:|---:|---:|---:|
| 6 | 27 | 50 | 54 | 194 | 33 | 8 |
| 14 | 60 | 113 | 124 | 196 | 32 | 16 |

For every passing table the [checker](matching49.cpp)
finds a first edge at the new floor with normalized labels
among the last three lines of the ten-point exclusions.
That edge has row sum fourteen. This proves both bounds.

## Replay

~~~sh
python3 -B low_excess.py
for h in 6 14
do
    g++ -std=c++17 -O3 -Wall -Wextra -DCOVER_$h matching49.cpp -o /tmp/low-excess
    leancap-run /tmp/low-excess
done
~~~
