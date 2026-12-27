# One marked point at fourteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In every coloring of the five-sets of thirteen points with different
names on disjoint sets, **some nine points see at least five names**.
There is no restriction on the total number of names.
Five is sharp by ordinary Kneser coloring. Equivalently, at order
fourteen the price of $1+w\mathbf1_{x\in S}$ is **$6+w$** for every
nonnegative integer $w$, by the [local formulation](seven-fourteen.md#the-local-problem).

Suppose every nine points see at most four names. By the
[seven-point theorem](seven-fourteen.md#the-local-problem), every
seven points see at most three and some eight-point set $D$ sees
four. Denote those four names by $C$ and the remaining five points
by $H$. Call a five-set exceptional if its name lies outside $C$.
Every exception uses at least two points of $H$, since $D$ with
any one added point already sees all four names of $C$.

## Two configurations of exceptions

First consider the **pair case**, two disjoint exceptions each using
two points of $H$. If this does not occur we obtain a more rigid
configuration as follows.

For each pair $R$ of $H$, write $G_R$ for the triples of $D$ making
an exception with $R$. **Every ordering of $D$ has a triple of $G_R$
without consecutive points.** Indeed put the five points of $H$ in
a path with $R$ in its second and fourth positions. Complete a cycle
by appending the eight points of $D$ in the given order and the
marked point. The [merging test](seven-fourteen.md#a-test-by-merging-names)
forces disjoint stable exceptions. They must split $H$ as two and
three, by the exclusion of the pair case. Alternation on the path
forces precisely $R$ on the side with two. We also learn that
$H\setminus R$ occurs as the three-point trace of an exception.

Take disjoint pairs $R,T$ of $H$. Some triples of $G_R,G_T$ meet
in **exactly one point**. They cannot be disjoint by our case
assumption. Suppose instead that all cross-intersections have size
at least two. There are two triples in $G_R$ meeting in at most one
point. Indeed a family of triples intersecting pairwise in at least
two has a common pair or lies on four points. To see this, take
two different triples $abc,abd$. A triple missing the pair $ab$
must be $acd$ or $bcd$, and its presence restricts all triples
through $ab$ to the same four points. Either alternative can be
excluded by putting the pair or the four points consecutively.

Two disjoint triples in $G_R$ cannot both be met twice by any
triple in $G_T$. If two meet at $p$ and one of them is $pab$, every
triple of $G_T$ must contain $p$ and at least one of $a,b$. Putting
$a,p,b$ consecutively is impossible. This proves the assertion and
gives the **wedge case**.

## Missing names on eight windows

Number $D$ from 0 to 7, $H$ from 8 to 12. Use $R=\{8,9\}$ and
$T=\{10,11\}$. Normalize the first exception to $012+R$. The
second is $345+T$ in the pair case and $034+T$ in the wedge case.
Keep the first exception's name as 4. Replace all other names outside
$C$ by a single symbol 5. Disjoint sets can now share only symbol 5.
The second exception uses symbol 5 in the pair case and either
4 or 5 in the wedge case.

For each $i\in D$ choose a window containing $D-i$ but missing at
least one name of $C$. Whenever we add a pair to $D-i$ in the table,
the resulting nine points contain one of the two fixed exceptions.
For the seven-point window use the seven-point theorem directly.

| Case | Points in the order used | Pair added, by block |
|---|---|---|
| Pair | $012,\ 345,\ 67$ | $T,\ R,\ R$ |
| Wedge | $12,\ 34,\ 567,\ 0$ | $T,\ R,\ R,\ \varnothing$ |

Record one missing name at each window. No name occurs more than
five times in this word. A five-set in $D$ with that name must
contain all the corresponding points. Permute the four names
freely and the points within each displayed block. These
permutations preserve the fixed exceptions and the window rules.
Keep the lexicographically first word under these permutations.
There are 188 possible words in the pair case and 359 in the wedge
case. No exchange of the two exceptions is used.

This small list makes the final contradictions practical. A single
choice of missing name excludes it from every retained five-set in
the corresponding window, including those with one or two points
of $H$.

## Replay

Run the scripts named below from this directory with Python assertions
enabled. The last step validates both [proofs](local-certificates/)
using the [propagation checker](local-thirteen.md#certificate-specification).
The first two scripts check the earlier lemmas.

```bash
python3 -B square_cube.py
python3 -B seven_fourteen.py
python3 -B one_fourteen.py
```

| Case | Input clauses | Inferred clauses through the empty clause |
|---|---:|---:|
| Pair | 79453 | 8310 |
| Wedge | 83857 | 7130 |

[The verifier](one_fourteen.py) independently enumerates all words.
As in the seven-point test, use rows for all subsets of sizes five
through nine, lexicographic within sizes, and literal $6i+c+1$ for
symbol $c$ in row $i$. Retain five-sets using at most three points
of $H$. Their rows are singletons and other five-set rows are empty.
Larger rows collect symbols of retained subsets. After these variables
come the word selectors in lexicographic order. One must hold and
each excludes its indicated names from the eight windows.

The remaining inputs specify single choices, the four names on $D$,
the fixed exceptions, inclusion of rows, the bounds on seven and nine
points and disjointness for symbols 0 through 4. For every $i\in D$
some triple of $D-i$ with a pair of $H$ forms an exception, by the
[seven-point majority bound](seven-fourteen.md#what-remains-for-eight-points).
In the wedge case every pair and triple of $H$ occurs on an exception,
and disjoint sets each using two points of $H$ cannot both be
exceptions. The proof generator used Glucose 4 with the word choices
as assumptions in succession. The checker justifies every inference
from the input clauses or earlier verified inferences, without any
oracle for assumptions.
