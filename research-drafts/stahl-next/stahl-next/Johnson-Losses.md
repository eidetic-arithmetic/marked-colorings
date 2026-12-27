# A second compression removes every loss

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Reduction to one or two unmarked points

On $2m$ points at rank $m-1$, give each point a nonnegative
integer weight $e_i$, with total weight $W$. A point of weight
zero is unmarked. Fix $d\ge1$ and suppose $W+2d+1$ intersecting
families meet all demands $d+e(S)$, with $e(S)=\sum_{i\in S}e_i$.

**If there are at least five unmarked points, we can delete any
even number $2j\ge4$ of unmarked points and reduce the rank by
$j$, with the same demand formula and number of families**, provided
at least one unmarked point and positive rank remain. In particular
we can go straight to one or two unmarked points according to parity
whenever the resulting rank is positive.

This strengthens the [single compression](Johnson-Palettes.md#middle-palettes)
by retaining the middle palettes even at a step where the demands
on some lower sets could fail.

## The invariant on the middle layer

At a step with $2a$ points and rank $a-1$, keep a palette $P(X)$
on each $a$-set, with $P(X^c)$ complementary to $P(X)$. Write
$$
                        I(S)=\bigcap_{X\supset S,\ |X|=a}P(X)
$$
for an $(a-1)$-set. The input conditions for the step are

1. $d+e(X)\le |P(X)|\le d+e(X)+1$ whenever both $X$ and $X^c$
   contain an unmarked point.
2. $|I(S)|\ge d+e(S)$ whenever $S$ omits at least one unmarked
   point.

Initially use [complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path).
Indeed the second condition then holds for every $S$, and the
first follows by dropping an unmarked point on each side.

Take an unmarked triple $U$ and replace it by an unmarked dummy
$\ast$. Write $M$ for the ground outside $U$. Define the new
middle palettes $P'$ on $(a-1)$-sets by the majority rule. For
an argument without $\ast$ adjoin one point of $U$, and for an
argument with $\ast$ replace it by two points of $U$. Among the
three resulting palettes at least two coincide. Indeed all three
satisfy condition 1 with the same weight. The intersection of
any two contains the list $I(S)$ for their common lower set $S$,
which omits at least one point of $U$. Thus any two of the smaller
size agree, a smaller is contained in a larger, and any two of
the larger size agree by applying the smaller case to complements.
Use the repeated palette as $P'$. The new palettes are complementary.
**They satisfy condition 1 at every middle set**, since all original
lifts had an unmarked point on both sides.

We now check the new lower lists $I'$. We use the elementary fact
that if three sets of size at least $D$ lie in a common set of
size at most $D+1$, then all elements belonging to at least two
of the three form a set of size at least $D$. Indeed each of the
three omits at most one name, so at most one name can be omitted
twice.

* If $S\subset M$ has size $a-2$, take the three lists $I(S+v)$
  for $v\in U$. They have size at least $D=d+e(S)$ and lie in
  $P'(S+\ast)$. In fact every $v$ occurs in one of the two or
  more pairs witnessing that palette. Every reduced extension
  $S+i$ with $i\in M$ outside $S$ has a majority palette containing
  at least two of the lists. Hence $|I'(S)|\ge D$ by the fact above.
* For a site $A+\ast$, $|A|=a-3$, use the three lists
  $I(A\cup(U\setminus\{v\}))$ for $v\in U$. Again all have size
  at least $D=d+e(A)$, and each extending majority palette contains
  at least two. The three lists lie in $P(A\cup U)$. When
  $|P(A\cup U)|\le D+1$ we obtain $|I'(A+\ast)|\ge D$.
  The bound on $P(A\cup U)$ holds if $M\setminus A$ contains
  an unmarked point, and always holds if condition 1 on the input
  was valid at every middle set.

Thus each step preserves both input conditions. The first step
establishes condition 1 everywhere, and from the second step
onward condition 2 holds everywhere as well. No deficient list
from the first step has been used, because every lower list entering
the three-list argument omits a point of the new triple.

At the last step give each site its common list. Two disjoint sites
extend to complementary middle sets and so have disjoint lists.
The names therefore give intersecting families, as required.

## Quantitative bound after only one compression

Suppose $m\ge3$ and there are at least three unmarked points.
At the first step the possible losses occur only at sites
$A+\ast$ with $Z=M\setminus A$ an entirely marked $m$-set.
Here one can allow lists outside $I'(A+\ast)$, because distinct
sites containing $\ast$ already intersect. Keep the common lists
at every site avoiding $\ast$.

For a fixed such $A$ take $D=d+e(A)$ names $Q_v$ from each
$I(A\cup(U\setminus\{v\}))$. Say a name in their union is blocked
if it occurs on one of the disjoint sites $S\subset Z$ without
$\ast$. Write $S=Z\setminus\{i,j\}$. The palettes
$P'(A+i+\ast)$ and $P'(A+j+\ast)$ both omit the name by
complementation. Each contains at least two whole lists $Q_v$,
so the blocked name belongs to just one list. Moreover each
palette $P'(A+i+\ast)$ omits **at most one name** in the union.
Indeed its three input palettes are nested and differ by at most
one name, and their union contains all $Q_v$. Thus distinct blocked
names require disjoint pairs $\{i,j\}$. There are at most
$\lfloor m/2\rfloor$ blocked names in total, and choosing the least
affected of the three lists loses at most $\lfloor m/6\rfloor$ names.

For another bound put $s=|\bigcup_v Q_v|-D$. For every $i\in Z$
the three nested palettes just used have maximum size at most
$D+e_i+1$, so $s\le 1+\min_{i\in Z}e_i$. The blocked names from
any two lists lie outside the third, so the least affected list
loses at most $\lfloor s/2\rfloor$. Using the unblocked names
independently at each such site gives total loss at most
$$
 \sum_{\substack{Z\ {\rm entirely\ marked}\\|Z|=m}}
 \min\left\{\left\lfloor\frac m6\right\rfloor,\,
       \left\lfloor\frac{1+\min_{i\in Z}e_i}{2}\right\rfloor,\,
       d+e(M\setminus Z)\right\}.
$$
In particular for $t$ marked points the loss is at most
$\binom{t}{m}\lfloor m/6\rfloor$ and every loss lies on a site
containing **every** remaining unmarked point.
