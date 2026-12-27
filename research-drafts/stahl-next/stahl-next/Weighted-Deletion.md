# Deleting a pair without reducing the excess

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Weighted complete fold](Median-Folds.md#a-complete-fold-on-the-remaining-weighted-layer) · [A limit to iteration](Fold-Obstruction.md)

## One rank reduction

Let a weighted binary list on the middle layer of $2n$ points,
$n\ge2$, have total weight $N$, edge cost at most $b=2s+1$
for integer $s\ge1$, and
$$
                V\le 2b-1
$$
on every square of disjoint exchanges. Here $V$ is
[half the sum of distances to a median](Median-Folds.md#retaining-all-unprocessed-square-inequalities).
Suppose $N>b$ and every label is opposite at complements.
On deleting **any** two points one obtains a weighted binary
list of total weight $N-2s$ on the remaining middle layer
with every label still opposite and edge cost at most $b$.
Thus $N-2ns$ is unchanged. Integers in the original list
suffice for the hypothesis on $V$ by the common neighbor
argument.

More precisely write $H$ for the original random bit,
sampling the label proportionally to weight. The new random
bit can be obtained by first taking a random lift of the
remaining layer into the original one, commuting with the
complement operation and adding one of the two deleted
points. Then evaluate an independent copy of $H$ on that
lift. This is a statement about entire bit tables.

For the proof, use a fraction $2s/N$ of the weight of
**each** bit for the designations of the pair, splitting
equally between the two owners. Every fiber has positive
weight of errors changing on it, since at least $N-b$
weight of original bits stays fixed. Consequently the
[complete fold](Median-Folds.md#a-complete-fold-on-the-remaining-weighted-layer)
identifies the two states of every fiber, in every realization.
It preserves complementation and the transverse bound.
The resulting list on the remaining layer has the claimed
random-bit description since the retained fractions are
all equal. There are only finitely many different lifts.

## Exact evolution of a two-point distance

Use probabilities, dividing Hamming distances by total
weight in either list. Take any two remaining states $z,w$
and consider their two fibers, with sides numbered $0,1$
using the same convention. Let $d$ be the mean of the two
old probabilities of disagreement on corresponding sides.
Write $a$ for the probability that the bit changes on both
fibers, agreeing on corresponding sides, and $c$ for the
probability that it changes on both with opposite orientations.
Then the probability $p$ that the lift uses different sides
and the new probability $d'$ of disagreement are
$$
      p=\frac{d-c}{1-a-c},\qquad
      d'=d+p(a-c)=p+c(1-2p).                                  \tag{1}
$$
Indeed the union of changing error sets has relative weight
$1-a-c$, and the reversal weight plus half the symmetric
difference is $d-c$. The mean on opposite sides is
$d+a-c$. These observations give (1) by the
[priority calculation](Complete-Fold.md#priority-and-the-transverse-cost).
In particular for normalized distances at most a half in
the output the probability of using different sides is at
most that distance, and the reverse inequality holds above
a half, provided $c<1/2$. The formulas also give
$$
                   d'\le d/(1-a)
$$
when $a<1$, by subtracting $d$ and using
$d-c\le d(1-a-c)/(1-a)$ if $d\le1-a$, which holds by the
definition of $a$.

For an edge $zw$, the union of the oriented sides of its
two fibers forms a square, with $a+d$ equal to its normalized
$V$. Therefore $a+d\le(2b-1)/N$, and
$$
             (N-2s)d'\le (N-2s)\frac{d}{1-(2b-1)/N+d}
                       \le b
$$
when $N>2b-1$, using $d\le b/N$. For $N\le 2b-1$ the
output total weight already bounds its edge cost by $b$.
This is a direct check of the transverse estimate.

## Failure of iteration for fractional stars

For $n\ge3$ give each of the $2n$ point indicators weight
$s+1/4$. This list is opposite, has edge cost $b-1/2$,
and has $V=2b-1$ on every square. Its total weight is
$N=n(b-1/2)$. For each new edge we have $d=a=1/n$
and $c=0$, so (1) gives $d'=1/(n-1)$. Each new name is
itself a signed point indicator. Indeed the first winning
designation is a copy of a point outside the deleted pair,
the same on all fibers, so each deleted point bit becomes
a signed copy of that outside bit. All remaining points
have equal total weight by symmetry. The new total weight
is $(n-1)(b-1/2)+1/2$. Consequently on every remaining
square
$$
                V=2b-1+\frac1{n-1}.
$$
At $n=3$ even changing the lift cannot help. On four
points both diagonals of the remaining square are antipodal.
Its $V$ must equal the entire output weight.
Thus even with opposition the two weighted inequalities
do not suffice to repeat this uniform deletion. This
example uses fractional initial point weights and has
excess $n/2$.
