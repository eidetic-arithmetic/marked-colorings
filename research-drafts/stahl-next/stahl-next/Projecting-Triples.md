# A triangle on three unmarked points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Ninety losses at twelve points

Let twelve points carry nonnegative integer weights of sum $W$. Use
$W+3$ intersecting families of five-sets, with demand $1+e(S)$ on
$S$, where $e(S)$ is its weight. Suppose one family is contained in
the five-sets meeting a fixed **unmarked triple** in at least two
points. Then the minimum total deficit, counting multiplicities,
is **90**.

Indeed, use the weight stars and strict majorities on disjoint
blocks of sizes three, three and five, with the prescribed triple
as the first block. A miss must contain the spare point, one
point from each triple and two from the five-block. This gives
$3^2\binom52=90$ misses. For the lower bound use the following
reduction with $k=5,d=1$ and the [marked nine-point theorem](marked-nine.md#thirty-losses-at-nine-points-for-every-weighting),
which gives 30 at rank four.

## Projecting a triple

Take $k\ge2$ and $d\ge1$, with $2k+2$ points and the same weight
convention. Fix an unmarked triple $T$ with complement $U$ of size
$2k-1$. Even on just the $k$-sets using at most one point of $T$,
the deficit of $W+2d$ intersecting families against $d+e(S)$ is
at least **three times** the minimum deficit with the same number
of families and the same demand on the $(k-1)$-sets of $U$.
An additional color contained in the majority on $T$ does nothing
on the tested sites.

For each color, project its members $A+i$ with $i\in T$ to $A$.
Keep every $A$ appearing at two or more indices. Of those appearing
at just one index, keep the ones containing a uniformly random
point of $U$, chosen once for that color. This gives an intersecting
family. Indeed each multiply occurring projection meets every
projection of that color by using distinct indices. The other
retained projections share the random point.

Fix $A$ and put $b=d+e(A)$. Count $m$ colors occurring at multiple
indices and $s$ occurring at a single index. On the three extensions
of $A$ the loss is at least $(3b-3m-s)_+$. The complementary
$k$-set $U\setminus A$ cannot use any of these $m+s$ colors, so it
loses at least $(m+s-b)_+$. These four-site groups partition all
tested sites.

If $m\ge b$ the projection already meets demand. Otherwise put
$r=b-m$. Each singly occurring color survives with probability
$p=(k-1)/(2k-1)\ge1/3$. Even counting just $\min(r,s)$ of these
colors, the expected projected deficit is at most
$r-p\min(r,s)$. Three times this is at most
$$
     3r-\min(r,s)\le (3r-s)_++(s-r)_+ .
$$
Sum over $A$ and take expectations to prove the bound.

Conversely, a coloring on $U$ gives equality in this reduction
whenever each $A$ has at most $d+e(A)$ memberships. Lift each
membership to all three extensions. Give the complement any
$d+e(U\setminus A)$ names not used at $A$, possible by the palette
size. Two complementary sites from different groups both have
size $k$ in $U$ and hence meet. A complementary site is disjoint
from a lifted site only in its own group. Excess memberships
in the starting coloring can always be erased. Thus the minimum
on the tested sites is exactly three times the smaller minimum.
