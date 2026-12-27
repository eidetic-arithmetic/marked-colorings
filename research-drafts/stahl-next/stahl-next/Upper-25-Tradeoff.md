# Class size versus the cost of conflicting choices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take the [extension records](Upper-25-Exterior.md#the-rank-bound) at
rank $k$, with $r$ active records and deletion number $d$. Put
$b=n-2k+1$. Define
$$
 U(h,u)=\sum_i\binom{a_i+b}{i+b},\qquad u=\sum_i\binom{a_i}i
$$
using the greedy $h$-binomial representation, starting at $i=h$
with strictly decreasing upper entries. Set $U(h,0)=0$. For $h=0$ only this value is used, since $d>0$ in (2).
The size $f$ of the original class satisfies
$$
          f\le r+U\left(k-1,\binom{2k-1}{k-1}-r\right),
       \qquad r\ge\left\lceil\frac{(2k-1)d}k\right\rceil.        \tag{1}
$$
The right side is nonincreasing in $r$. At $k=5$ this gives
$f\le126$ if $d=70$ in any order, with equality attained by all
five-sets on nine points.

If $k\ge3$ and $t$ transversal pairs have a common center with $1\le t<k$,
and $d>0$, then
$$
\begin{split}
 L(t)&=\binom{n-1}{k-1}-\binom{n-1-t}{k-1},\\
 f-L(t)&\le 2d+
 U\left(k-1-t,\binom{2k-2-t}{k-1}-d\right)
 +U\left(k-2,\binom{2k-2-t}{k-2}-d\right).                    \tag{2}
\end{split}
$$
This bound also decreases weakly with $d$. The following are sample
upper bounds at rank five. Use the first column for $f$ and the
others for $f-L(t)$. Blanks exceed the [deletion limits](Lower-Nine.md#permutation-bound).
Run `python3 -B upper25_tradeoff.py` for the [integer calculation](upper25_tradeoff.py).

| $n$ | $d$ at least | (1) | $t=1$ | $t=2$ | $t=3$ | $t=4$ |
|---:|---:|---:|---:|---:|---:|---:|
| 16 | 1 | 3248 | 1344 | 553 | 197 | 5 |
| 16 | 3 | 3087 | 1036 | 357 | 36 | |
| 16 | 6 | 2597 | 784 | 189 | | |
| 16 | 16 | 1736 | 364 | | | |
| 16 | 35 | 777 | 70 | | | |
| 16 | 40 | 602 | | | | |
| 16 | 55 | 245 | | | | |
| 25 | 1 | 27938 | 8022 | 3043 | 1199 | 5 |
| 25 | 3 | 26802 | 5782 | 1755 | 63 | |
| 25 | 6 | 20822 | 3814 | 603 | | |
| 25 | 16 | 12386 | 1174 | | | |
| 25 | 35 | 3582 | 70 | | | |
| 25 | 40 | 2414 | | | | |
| 25 | 55 | 542 | | | | |

In particular the [single-repair conclusion at sixteen](Lower-Nine.md#choosing-a-single-repair)
forces its small class to have **no transversal pair** if it was
given only five-extension repairs. Indeed the conclusion requires
$d\ge\lceil(1187-f)/25\rceil\ge16$. With one transversal pair,
$L(1)=\binom{14}3=364$. Thus first $f\le364+364=728$.
Alternating the two inequalities gives successively
$$
  d\ge19,\quad f\le644,\quad d\ge22,\quad f\le560,\quad
  d\ge26,\quad f\le476.
$$
But [the projection budgets](Exterior-Links.md#a-lower-bound-from-all-projections)
give at least 509 members in every class. This use concerns the
**chosen** records, even if other four-extension options were available.

## From exterior rank to a shadow

Let $\mathcal H$ be a family of $j$-sets on $D+b$ points. Suppose
their exterior products on generic vectors in dimension $D$ have
rank at most $u$, and $h=D-j$. Assume $h>0$ or $u=0$. Then
$$
                           |\mathcal H|\le U(h,u).
$$
To see this, shift the family left. For a shift replacing point $q$
by $p$ whenever the replacement is new, vary the vector for $q$
as $v_p+\epsilon v_q$. For nonzero $\epsilon$ the rank is bounded
by the generic rank before shifting. If both swapped sets occur,
subtract the product on $p$ with the appropriate sign and divide by
$\epsilon$ to recover the original product on $q$. For sets containing
both points just divide by $\epsilon$. At zero this gives all shifted
products. Matrix rank cannot increase in the limit. The starting
vectors here can be generic for the shifted family, proving the
claim at every step.

After shifting, the sets on the first $D$ points are independent as
products, so there are at most $u$. Take their complements there, an
$h$-family. Any member of the shifted family using $i$ points outside
must allow **all** replacements of those points inside. Hence the
complement of its inside part is an $(h+i)$-set all of whose
$h$-subsets are in that $h$-family. Kruskal–Katona bounds these by
$\sum_s\binom{a_s}{s+i}$, attained by the colex segment. Multiply
by $\binom bi$ and sum over $i$, giving the claim by Vandermonde.
The case $h=0$ is immediate. For $h>0$, each increase of $u$ by
one adds at least one to $U$ by the nested colex construction.

## Using the witnesses

Use generic vectors in dimension $2k-1$. For each active record
$X$, the member $E_X$ is the unique member missing $X$, and they
are [all distinct](Upper-25-Exterior.md#omitting-a-point). Thus
the $r$ products on $X$ are independent, by pairing with the
products on $E_X$. Remove those $r$ members of $F$. Every remaining
member pairs to zero with all $r$ products, leaving rank at most
$\binom{2k-1}{k-1}-r$ by the perfect exterior pairing. This proves
(1) by the shadow bound, using the block cover estimate for $r$.

For (2) let $x$ be the center and $P$ its $t$ leaves. Every record
meets each pair, since avoiding one allows at most two extensions.
In a disjoint pair of records one, say $X$, contains $x$ and misses
$P$, while the other $Y$ contains $P$ and misses $x$. Thus the
disjointness graph is bipartite and has a matching of size $d$ by
König's theorem. Fix its $d$ pairs $(X_i,Y_i)$.

All members through $x$ meeting $P$ account for $L(t)$ by maximality.
On the $n-1-t$ points left after removing $P+x$, consider two families.

* Members through $x$ missing $P$, with $x$ removed, have size
  $k-1$. For each $Y_i-P$ the unique disjoint member is
  $E_{Y_i}-x$, since $E_{Y_i}$ is $X_i$ plus a point outside
  $X_i\cup Y_i$. Thus deleting these $d$ witnesses leaves rank at
  most $\binom{2k-2-t}{k-1}-d$ in dimension $2k-2-t$.
* Members missing $x$ all contain $P$. Remove $P$ to obtain sets
  of size $k-t$. For each $X_i-x$ the unique disjoint member is
  $E_{X_i}-P$. Deleting these witnesses leaves rank at most
  $\binom{2k-2-t}{k-2}-d$ in the same dimension.

In both cases the witnesses are distinct and the pairing is between
complementary exterior powers, just as in (1). Apply the shadow
bound separately and restore the deleted witnesses to get (2).
