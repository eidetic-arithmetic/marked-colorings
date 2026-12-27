# A sharp sum after the two-set extremizer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $\mathcal U,\mathcal V$ be two families of four-sets on $n\ge12$
points. Each has empty total intersection and at least three members.
Every member of one meets every member of the other. Then
$$
             |\mathcal U|+|\mathcal V|\le D_4(n)+3,
$$
where
$$
 D_r(n)=\binom n4-2\binom{n-r}4+\binom{n-2r}4
              -\binom{n-r-1}3+\binom{n-2r}3 .
$$
This is sharp. Take $1234,5678,1235$ and all four-sets meeting them.
Relative to [Frankl's unrestricted sum, Theorem 4.1](https://arxiv.org/pdf/2209.01826#page=10),
requiring three members on each side saves
$\binom{n-5}3-\binom{n-8}3-1$.

In particular, in a maximal intersecting five-family on $N\ge14$
points with exactly one transversal pair, assume at least three members
miss each endpoint. The size is at most
$$
                  \binom{N-2}3+D_4(N-2)+3.
$$
Indeed the two links using just one endpoint cross-intersect. A common
point in either link gives a second transversal pair. This gives a
strict reduction of [the allowance $T_1$](five.md#normalization-and-capacities)
unless some point has just two exceptions.

## Two small bounds

**Four-sets meeting a list.** A list of at least three distinct
$r$-sets with empty intersection has at most $D_r(n)$ four-sets
meeting the whole list, for $r=3,n\ge10$ or $r=4,n\ge12$.
Choose a minimal sublist with empty intersection, padding to three
if needed. In a minimal sublist of size $s$ each member misses a
point common to the others. These points are distinct, so $s\le r+1$.

The calculation in [cross_four.py](cross_four.py) enumerates the
cell sizes of the selected rows. For every nonempty proper subset of
the rows choose how many points lie in just those rows. For $s>3$
reserve the distinct points just described. Use row sums $r$ and
require distinct rows. There are 21 ordered tables for triples and
54 for four-sets. For each table and each subset $I$ of rows let
$u_I$ be their union size. The number of four-sets meeting all rows
is $\sum_I(-1)^{|I|}\binom{n-u_I}4$. Subtract from $D_r(n)$.
All forward differences of orders zero through four at the starting
order are nonnegative. The binomial expansion thus proves the bound
on the entire ray. Two disjoint $r$-sets and a third obtained by
swapping one point from the first for a point of the second give
equality.

**Two triple families.** For nonempty cross-intersecting triple
families on $m\ge10$ points the sum is at most
$$
 B=\binom m3-\binom{m-3}3+1.
$$
If both have at least two members the sum is at most
$B-d=2\binom{m-1}2$, where $d=\binom{m-4}2-1$.
A singleton gives the first bound immediately. Otherwise apply
the lexicographic form of Kruskal–Katona to replace both by initial
lexicographic segments of their respective sizes. Indeed the
complements of the first family in reversed point order now form
an initial colex segment. Their triple shadow has minimum size and
corresponds to the final lex segment, leaving room for the other
initial family.

If both consist of triples through 1 we are done. Otherwise one
contains the full star at 1 and hence the other uses only triples
through 1. Remove 1 from the latter to get $s\ge2$ pairs. For
$s\le m-2$ these form a star at 2. Triples of the first family
off 1 must hit all $s$ pairs. There are at most
$\binom{m-2}2+\binom{m-2-s}{3-s}$ such triples, taking a negative
lower index as zero. The last term plus $s$ is at most $m-2$.
For $s>m-2$ the pairs include the full star at 2, forcing every
triple off 1 through 2. Remove 2 from those triples. The resulting
pairs and the $s-(m-2)$ pairs off 2 in the second family
cross-intersect on $m-2$ points. Their sizes sum to at most
$\binom{m-2}2$ by the regular bipartite graph of disjoint pairs.
This proves both bounds.

## A blocked shift

Use the simultaneous shifting argument of
[Frankl, Section 4](https://arxiv.org/pdf/2209.01826#page=11).
Whenever it changes the families, shift a larger point $j$ to a
smaller point $i$ in both, retaining each old set whose replacement
is already present. Do this only if both families still have empty
intersection. Cross-intersection is preserved. Indeed if a shifted
set became disjoint from a set still using $j$, the latter's
replacement was present and disjoint from the former original set.
The sum of point labels decreases.

If both families end shifted, [Frankl, Theorem 3.3](https://arxiv.org/pdf/2209.01826#page=7)
bounds the sum by $10\binom{n-5}2+10(n-5)+10$, which suffices.
Otherwise some shift would give one family, say $\mathcal U$, a
common point $i$. Every member of $\mathcal U$ meets $ij$.
Write $m=n-2$. On the remaining points let $X,Y$ be its triples
with just $i$, just $j$, and $P$ its pairs with both. Both
$X,Y$ are nonempty and they are disjoint as lists. A common triple
would keep a member through $j$ alone on shifting.

Write $X',Y'$ for the corresponding triples of $\mathcal V$ and
$Z$ for its four-sets off $ij$. It contributes at most $\binom m2$
members through both. Put
$$
 R=D_3(m)-d,\qquad
 D_4(n)+3=\binom m2+2B+R.
$$
We must bound
$$
 (|X|+|Y'|)+(|Y|+|X'|)+|P|+|Z|\le 2B+R.             \tag{1}
$$
The two parentheses are cross-intersecting sums. Also $Z$ must
meet every member of $X,Y,P$, which together have empty intersection.
We may assume $|\mathcal U|>3$, by the four-set list bound.

If $Z$ is empty, both $X',Y'$ are nonempty. Here $|P|\le\binom m2$
and we have $\binom m2\le R$. If $Z$ is nonempty with a common
point $v$, at least one member of $X,Y,P$ misses $v$, giving
$$
 |Z|\le\binom{m-1}3-\binom{m-4}3,\qquad
 |P|\le\binom m2-\binom{m-4}2 .
$$
The parentheses cost at most $2B+d$. Indeed any empty primed
family leaves its opposite unprimed family of size at most
$\binom m3-\binom{m-4}3=B+d$ by one member of $Z$. If both
are empty this bound applies to the sum since $X,Y$ are disjoint.
These estimates give (1).

## When the four-sets off the pair have no common point

Now $|P|\le16$. To find a pair hitting $Z$, choose one point
in one fixed member and the other in a member missing the chosen
point. In fact
$$
 |P|+|Z|\le
 \begin{cases}
 D_3(m)& |P|\le1,\\
 R & |P|\ge2 .
 \end{cases}                                                   \tag{2}
$$
If $P$ is empty, use the list bound on $X\cup Y$. If $P$ is the
singleton $ab$, count members of $Z$ through both points or just
one. For each single endpoint use a member of $X,Y$ missing it.
This gives $|Z|\le\binom{m-2}2+2(\binom{m-2}3-\binom{m-5}3)$.
For two distinct pairs of $P$,
$$
 |Z|\le\binom{m-1}3-\binom{m-4}3+\binom{m-3}2.
$$
For adjacent pairs use the bound through their shared point
and require both other points when it is absent. For disjoint
pairs the right side counts all four-sets meeting both.
These bounds give (2).

If both primed lists are empty, $B+d\le2B-d$ suffices by (2).
Otherwise some unprimed list, say $X$, has at least two members
unless $|P|\ge2$. When $Y'$ is empty, take $X$ as its opposite
regardless of size. When both primed lists are nonempty and both
unprimed lists are singletons, (2) already suffices.

* If $|Y'|\ge2$ and $|X|\ge2$, their sum is at most $B-d$.
* For $|Y'|\le1$, if $X$ has a common point then
  $|X|+|Y'|\le\binom{m-1}2+1\le B-d$.
* For $|Y'|\le1$ and $X$ with empty intersection, apply
  [Frankl, Theorem 4.1](https://arxiv.org/pdf/2209.01826#page=10)
  to $Z,X$ at ranks four and three. It gives
  $|Z|+|X|\le\binom m4-2\binom{m-3}4+\binom{m-6}4+2$.
  Adding $1+16$ still gives at most $B+R$.

In each case the other parenthesis costs at most $B$. This proves
(1) and the theorem. Run `python3 -B cross_four.py` for the list calculation
and all polynomial comparisons in `margins`, using the same forward
difference test from $n=12$.
