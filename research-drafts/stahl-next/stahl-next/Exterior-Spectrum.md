# Five-extension choices cannot cover the deficiencies

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at sixteen there must be **at least
fifteen distinct deficient four-sets without a five-extension choice
or a four-extension choice in a class larger than 936**.
At each one the [eleven-point overlap](Five-Lift.md#theorem) is
compulsory. In particular it would suffice to exclude that one local
profile to finish order sixteen.

Take maximal families. By [the unit reduction](Lower-Seven.md#theorem)
and [the three-center obstruction](Distinct-Leaf-Centers.md#result)
we have five unit marks and twelve families. For each family $F$ keep
the records consisting of its transversal four-sets and **all** four-sets
with exactly five extensions. In classes larger than 936 include
also the four-sets with exactly four extensions. Let $d_F$ be the fewest deletions making
these records intersecting. We prove
$$
                           \sum_F d_F\le111.                       \tag{1}
$$
The [shorter-trace bound](Upper-25-Cores.md#theorem) supplies at
least $e(X)$ transversal records at every four-set $X$. Before the
deletions the loss against $1+e(X)$ is therefore one on exactly
the deficient four-sets lacking all of these choices. After
the deletions there must be [at least 126 losses](Multiple-Loss.md#theorem)
since twelve names save three colors at rank four. This gives the
claim by (1).

The key point in (1) is that the **same** $d_F$ constrains all
restrictions of $F$. A large value forbids large point degrees.
Apply the same constraint one order down and it simultaneously
forbids small point degrees. The spectrum requires variance.

## Recursive size bounds

For a small class, of size at most 936, write $d=d_F$. For $10\le m\le16$ bound the size of the restriction
to **any** $m$ points by $S_m(d)$. Start at $S_{10}(d)=126$.
For $m\ge11$ test candidate sizes $0\le f\le\binom{m-1}4$.
Every degree is at least
$$
                    l=\max(0,f-S_{m-1}(d)).
$$
Write $M$ for a possible maximum degree. Require
$$
 l\le5f/m\le M\le\min(f,L_m(d)),\qquad
 K(f-M,m-6,4)\le\binom{m-1}4-M,
$$
where $L_m$ is the [restricted link bound](Exterior-Links.md#a-link-bound-in-arbitrary-rank)
and $K(s,k,t)$ the Kruskal–Katona minimum $t$-shadow of $s$ sets
of size $k$. The last test uses complements of the $f-M$ members
missing a maximum-degree point, taken on the other $m-1$ points.

Let $a=\binom{m-5}5$, $b=\binom{m-6}4$, $c=\binom{m-8}2$,
$V=\binom m5$. The degree variance test is
$$
 \frac{\binom{m-2}4}{b-c}
          \left((a+c)\frac{f^2}V-cf\right)
          \le m(M-5f/m)(5f/m-l).                              \tag{2}
$$
Indeed in the disjointness matrix the constant and point eigenvalues
are $a,-b$ and the others are at least $-c$. The characteristic
vector of the intersecting family has quadratic form zero. Its squared
point projection is the sum of squared degree deviations divided
by $\binom{m-2}4$, by the point incidence Gram matrix. This gives
the lower bound on the sum. For the upper bound sum
$(M-d_x)(d_x-l)\ge0$ over the degrees $d_x$. See also the
[variance argument at sixteen](Sixteen-Triangles.md#large-small-classes).
For fixed $f$ test only the largest $M$ passing the previous inequalities,
since it maximizes the right side of (2). Use the largest surviving
$f$ for $S_m$.

| $d$ | $S_{16}$ | $S_{15}$ | $S_{14}$ | $S_{13}$ |
|---:|---:|---:|---:|---:|
| 2 | 936 | 726 | 550 | 405 |
| 16 | 833 | 659 | 511 | 386 |
| 20 | 810 | 643 | 499 | 374 |
| 25 | 797 | 631 | 491 | 373 |
| 26 | 765 | 610 | 477 | 364 |
| 35 | 735 | 587 | 461 | 354 |
| 36 | 595 | 494 | 403 | 322 |
| 40 | 478 | 408 | 343 | 284 |

## Additional bounds at sixteen

Call a class small at size at most 936. For a small class use
the [global size bound](Upper-25-Tradeoff.md#theorem) (1) and
the following additional caps at sixteen.

| $d$ at least | 3 | 6 | 7 | 8 |
|---|---:|---:|---:|---:|
| Size at most | 906 | 839 | 804 | 799 |

At size at least 900 use the [large small class classification](Sixteen-Triangles.md#large-small-classes).
In a triangle every record uses at least two vertices of the
triangle, giving $d=0$. With at most fourteen exceptions at a
point and $d\ge3$ the size is at most $882+14$. A fixed triple
in all exceptions gives three transversal pairs with common
center, so the [two-part bound](Upper-25-Tradeoff.md#using-the-witnesses)
gives $870+36=906$.

At size at least 800 let $g$ be the number of exceptions at
maximum degree. If $g\ge58$, [two points are common](Lower-Eight-Hundred.md#from-58-exceptions-to-a-common-pair).
Apply the two-part bound with two leaves at $d\ge6,7,8$ to get
respectively $650+189,650+154,650+140$. For $g\le57$ the link
bound gives at most $756+57,721+57,714+57$ respectively. This
proves all four caps.

For a large class use [the one-error bound](Lower-Extension.md#all-colors-together)
which includes the four-extension choices. If $d_F=1$, some record
avoids the maximum-degree center. At least three of its extensions
avoid the center too. Thus by the [large-class table](Lower-Five.md#charging-subsets-of-the-three-centers)
the original charge is at least 319 at an ordinary center and 375 at
a marked one, since at a marked center
[four common leaves are impossible](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
Relative to the respective baseline charges 209 and 348 this
costs at least **27 more** in either case.

## The joint computation

Let $j$ count small classes, $o$ large classes assigned to ordinary
points at maximum degree. We have [at least five small classes](Lower-Five.md#theorem).
There are [at most three excess assignments](Lower-Paid.md#theorem),
so $o\le3$. Their ordinary points are [distinct](Distinct-Leaf-Centers.md#five-units-with-three-excesses-and-one-ordinary-assignment).

Delete any $i=0,\ldots,o$ of those ordinary points and their assigned
classes. Set $m=16-i$. At most $12i$ missing payments result since
each erased class has [at most twelve exceptions](heavy.md#two-four-sets-suffice-above-triangle-size).
For each retained class charge $\binom{m-1}4$ minus the restricted
size. The total charge is at most $(7-i)\binom{m-1}4-\binom m5+12i$
by summing demand. Subtract the [projection charges](Lower-Units.md#original-and-projected-bills)
$J_i,H_i,D_i$ respectively for small, ordinary large, marked large.

| $i$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $J_i$ |429|270|157|82|
| $H_i$ |209|125|69|34|
| $D_i$ |348|215|123|63|

Thus the remaining room is
$$
 B_i=(7-i)\binom{m-1}4-\binom m5+12i-jJ_i-(o-i)H_i-(12-j-o)D_i.
$$
If $l$ large classes have $d_F=1$, subtract $27l$ from $B_0$.
For each small class with parameter $d$ subtract from each $B_i$
the amount
$$
 \left(\binom{m-1}4-J_i-\min(S_m(d),A(d))\right)_+ ,
$$
where $A(d)$ combines the global cap and all additional size caps
on sixteen. Require all the remainders nonnegative. Each small
class is retained at every deletion, which is what allows all these
inequalities on one vector of parameters.

Run `python3 -B exterior_spectrum.py`. The [integer checker](exterior_spectrum.py)
tests $0\le d\le70$ by [exterior rank](Upper-25-Exterior.md#the-rank-bound).
The table gives the largest $l+\sum_{\rm small} d_F$ allowed by
these inequalities. A dash denotes a negative budget or $j+o>12$.

| $j$ | $o=0$ | $o=1$ | $o=2$ | $o=3$ |
|---:|---:|---:|---:|---:|
| 5 |109|111|109|83|
| 6 |94|101|100|94|
| 7 |84|91|92|54|
| 8 |72|77|77|26|
| 9 |64|67|68|–|
| 10 |53|52|54|–|
| 11 |34|45|–|–|
| 12 |27|–|–|–|

For each identical charge vector keep the largest $d$. For each
$l$ try these values in nonincreasing order with repetition. Stop a
branch when a budget fails or when even using the current $d$ for
all remaining classes cannot improve the maximum. This proves (1).
In particular for $j\ge6$ the required number of deficient four-sets
with **all three choices small** rises to at least 25, and for
$j\ge7$ to at least 34.
