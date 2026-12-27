# Five extensions on nine points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Permutation bound

Let $F$ be a maximal intersecting family of five-sets on $n\ge10$
points. Let $C$ consist of its transversal four-sets. Add to $C$
any selection of four-sets having exactly five extensions in $F$,
forming $B$. The following numbers of deletions from $B$ suffice
for intersection.

| Number of transversal pairs in $F$, at least | Deletions |
|---|---:|
| 0 | 70 |
| 1 | 35 |
| 2 | 15 |
| 3 | 5 |
| 4 | 1 |
| 5 | 0 |

The result is uniform in $n$. The first bound is attained by all
five-subsets of nine points, by Erdős–Ko–Rado. For the second,
fix two points $p,q$ and seven others. Take all five-sets containing
both $p,q$, and all sets containing one of them and four of the
seven. This is maximal. A set missing both can miss a member through
both, and one using only $p$ and at most three of the seven misses
a member through $q$. The four-sets using one of $p,q$ and three of
the seven have exactly five extensions. Their disjointness graph
is regular bipartite on $35+35$ vertices.

## Active four-sets

Call a member of $B$ active if it is disjoint from another member.
Each $X\in C$ has all its extensions in $F$ by maximality. If $X$
has just five, some member misses $X$ and must contain all five
extension points. Thus the unique member missing $X$ is the
five-set $E_X$ of these points.

If $X,Y\in B$ are disjoint, neither can be in $C$, since some
extension of the other misses it. Moreover $Y$ has just one
extension missing $X$, necessarily $E_X$. Write $E_X=Y+i$
and similarly $E_Y=X+j$. The extra points $i,j$ lie outside
$X\cup Y$ and must coincide since $E_X$ meets $E_Y$. Therefore
$$
                    U_X=X\cup E_X=Y\cup E_Y=U_Y .
$$
The active vertices split into blocks, each supported on a nine-set.
Members of different blocks intersect.

Take a uniformly random linear order of the ground. For every active
$X$ use the event that $X$ comes first in $U_X$, of probability
$1/126$. Within one block the events are disjoint. Between blocks
they are still disjoint. Indeed if $X$ comes first then it precedes
a disjoint neighbor $Y$. Likewise $X'$ in another block would precede
a disjoint neighbor $Y'$. A point in $X\cap Y'$ would have to
precede and follow a point in $X'\cap Y$. Consequently there are
at most 126 active vertices. In each block some point occurs in at
least a $4/9$ fraction of them. Keep the vertices using that point
in each block and all inactive vertices. At most 70 are lost.

## Fixed transversal pairs

Transversal pairs are intersecting by maximality. If they contain
a triangle, every member of $B$ uses at least two vertices of that
triangle, since avoiding a transversal pair allows at most two
extensions. Otherwise take $s$ such pairs with common center $x$,
$1\le s\le4$, and let $P$ be their $s$ leaves. In a disjoint pair
of members of $B$, one contains $x$ and misses $P$, the other
contains $P$ and misses $x$. Thus every active block contains $P+x$.
Remove the active vertices missing $x$. Each such $X$ has the event
$$
           X\setminus P\text{ comes first in }U_X\setminus(P+x)
$$
in a uniform order off $P+x$. By the same argument these events are
disjoint. The intersections used in the argument survive outside
$P+x$, since they involve two different sides. This gives
$\binom{8-s}{4-s}$ removals. With five leaves no active vertex
can miss the center.

## Choosing a single repair

In the situation of [the spread theorem](Lower-Spread.md#theorem)
keep the full transversal four-sets $C_F$ of each family. At each deficient $X$
choose **just one** additional incidence with four or five extensions.
Use $B_F$ for the resulting records. These meet the rank-four demand,
so the same proof forces some $F$ of size $f\le799$ to need at least
$\lceil(1187-f)/25\rceil$ deletions from $B_F$ for intersection.
In particular if this family has two transversal pairs, at least
$\lceil(1187-f)/25\rceil-15$ of its chosen repairs have exactly four
extensions. If it has even one transversal pair and only five-extension
repairs, it needs at least sixteen active four-sets on each side
by the bipartite matching argument there.

Let $\mathcal S$ be the classes of size at most 799 and, for each
$F\in\mathcal S$, let $b_F$ be the appropriate number in the table.
Count as $a$ the deficient four-sets having only four-extension
repairs among the choices with four or five extensions, and with
all these choices in $\mathcal S$. Give these $a$ repairs to
$\mathcal S$ and otherwise avoid four-extension choices there.
Then
$$
 a+\sum_{F\in\mathcal S} b_F+
          \sum_{F\notin\mathcal S}\delta_F\ \ge\ 126 ,
$$
using the [previous error bounds](Lower-Eight-Hundred.md#combining-the-bounds)
for the last sum. If every class of size at most 799 has at least
two transversal pairs, at least one deficient set has only four-extension
choices and all those choices are on such classes.
