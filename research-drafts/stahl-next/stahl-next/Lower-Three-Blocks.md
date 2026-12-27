# A matching from three disjoint cores

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On sixteen points with arbitrary nonnegative integral weights, suppose
$7+W$ intersecting families supply $1+e(S)$ colors to every five-set.
At a deficient four-set $X$ use the notation of
[the covering condition](Lower-Deficient.md#a-covering-condition-on-the-cores).
If $D=6$ then **only two cores of size at least two occur**. In
particular the profiles $225,234,333$ are impossible. This needs
neither maximality nor the minimum-mass assumption.

In the maximal case every deficient four-set now has a repair with
four or five extensions. The quantitative conclusion of
[the spread theorem](Lower-Spread.md#theorem) and the
[single-repair bound](Lower-Nine.md#choosing-a-single-repair)
hold unconditionally in a minimum-mass first failure on sixteen
points.

## Where the colors are forced

Suppose instead that three such cores occur. The
[equality profiles](Lower-Deficient.md#the-equality-profiles)
show they are disjoint blocks $A,B,C$ of sizes at least two with
sum nine. Put $U=A\cup B\cup C$ and let $Z$ be the remaining three
points off $X\cup U$. Among the restrictions off $X$, exactly one
family $R$ has empty core. For each $u\in U$ there are $e_u$
singleton cores there, and for $z\in Z$ there are $1+e_z$.
Call the original families giving those singleton cores their
respective singleton families.

For any set $L$ put
$$
                   w(L)=\sum_{K=A,B,C} (|L\cap K|-1)_+.
$$
Each five-set in $U$ containing no block requires $R$ and every
singleton family centered at any of its points. Indeed no other
family can help. Consequently

* every original member of $R$ has $w\ge2$;
* every original member of a singleton family at $u\in U$ missing
  $u$ also has $w\ge2$.

In fact if $w(E)\le1$, the largest subset of $U\setminus E$ containing
no block has size $6-w(E)\ge5$. In each block one may use any
$\min(|K\setminus E|,|K|-1)$ available points. When $u\notin E$,
one can insist on including $u$ and then trim to size five keeping it.
This produces a disjoint required member in either case.

For each $z\in Z$ and four-set $T\subset U$ which contains no block
and has $w(T)=1$, the site $z+T$ cannot use $R$. Thus every
singleton family centered at $z$ must contain it. It follows that an
original member $E$ of such a family missing $z$ either contains a
block or has $w(E)\ge2$. Otherwise at least one point in each block
is free outside $E$. Also some block of size at least three has two
free points. This holds in any block of size at least four since
$E$ uses at most two of it, and for $333$ it follows from
$|E\cap U|\le4$. Take $T$ with one free point in each block and an
extra free point in this larger block. Then $z+T$ misses $E$,
impossible.

## Twelve retained points

Pair the points of $X$ arbitrarily. In each block take one internal
pair, and put any two of the remaining three points of $U$ in a
fourth pair. Retain the twelve paired points. Consider five-sets
using at most one point of each pair. They avoid all whole blocks
and have $w\le1$, since the internal pairs supply at most one
point per block and the fourth pair adds at most one more in total.

Consequently $R$ supplies no color, and the singleton families supply
at most $e(S\cap U)$ colors at such a site $S$. The only other
families are the three giving the blocks and the $e(X)$ missing from
the restriction off $X$. These $3+e(X)$ families must supply
$1+e(S\cap X)$ on the entire matching, contradicting
[ten losses](ten-losses.md#theorem).
