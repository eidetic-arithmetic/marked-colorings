# Splitting the four rainbow colors into two pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The test

On twelve points consider the partial proper three-coloring
with intersecting misses and the corresponding four-color
rainbow transitions of [the fourth-color test](Separated-Four.md#the-test).
Fix any connected component containing an odd cycle. For two
groups of two colors each, use the supports
$$
                    S_I=\bigcup_{A,\ i\in I} P_i(A).
$$
**If $|S_I\cap S_J|\le1$ for some such partition $I,J$,
there are at least 90 misses.** There is no hypothesis on
six-sets. This includes two colors, each having a single
representative throughout. Indeed each of the two representatives
is then constant on edges, so their joint support is disjoint
from the other two.

The key ingredients are a product argument valid in arbitrary
rank and an estimate for the number of distinct sites of one
color in a reversible two-color system.

## Factoring two groups

Take a connected nonbipartite reversible system of $r$-sets
on $2r+c$ points with $c$ exterior colors, as in
[the paired classification](Paired-Rainbows.md#a-product-theorem-in-arbitrary-dimension)
but without any constraint on positive part sizes. Again
assume the extensions have a consistent proper coloring.
Let $I,J$ be any two nonempty groups partitioning the colors.

If at most one point is shared by the supports of the groups,
none is shared. The [single-point argument](Separated-Four.md#projecting-the-component)
works verbatim. For a swap $A'=A-x+t_i$ the point $q$ of
another color $j$ at $A$ can only have color $i$ or $j$
at $A'$, by comparing with opposite witnesses of all other
colors. Thus if $x$ is the only possible shared point, a
particular color for $x$ at a neighbor of $A$ persists under
arbitrary changes to representatives of the opposite group.
These sets of choices must intersect if both groups occur
at $x$, a contradiction. This assigns a fixed group to $x$
throughout the component.

Write $S=S_I$, $W=S_J$ for the disjoint supports. They cover
the ground since neighboring members are disjoint. Along a
transition $A,B$ the two counts in $S$ sum to $|S|-|I|$.
Connectedness and the odd cycle give a fixed count $p$
and $|S|=2p+|I|$. Similarly $|W|=2(r-p)+|J|$.

Define an exchange at $A$ by making a transition to $B$ and
returning with $x\in A$ instead of $t_i$, where $B+x$ has
color $i$. It replaces $x$ by $t_i$ in $A$. Exchanges alone
connect the family. Indeed any two members are connected by
an even walk. Each two-step walk through $B$ can be broken
into single exchanges by changing the transversal at $B$ one
choice at a time.

An exchange within one group preserves every exterior color
in the other group, by the one-exchange observation above.
Moreover, an exchange from $A$ in group $I$ still works if
the $J$ representatives at $A$ are changed arbitrarily.
Changing one of them exchanges two points in the $J$ group of
the intermediate member $B$, preserving the color at $x$.
Therefore two exchanges in opposite groups can be made using
a common transversal. They commute, since when returning from
the common $B$ one can make either change or both. In
particular the list of all available $I$ exchanges stays
the same through any $J$ exchange, using reversal for the
other inclusion.

It follows that the system is a full product
$\mathcal E\times\mathcal Y$ on $S,W$. From a base member
any path of exchanges can be reordered by group, and any
paths confined to the two groups can be combined. The labels
in each group therefore depend only on the choice in that
factor. The projections are reversible systems with connected
graphs and odd closed walks, by projecting transitions.
A factor of rank zero consists just of the empty set, with
a loop.

## One color of a reversible binary system

For a two-color factor of rank $k-1$ on $2k$ points, denote
its member family by $\mathcal E$. It has a connected
transition graph with an odd closed walk. As in
[the two-color integration](Exchange-Blocks.md#integrating-the-two-colors),
there is a coloring $f$ of the entire $k$-layer agreeing
with all extension labels and opposite on complementary sets.
In this coloring two adjacent $k$-sets in the Johnson graph
can have different colors **only if their intersection is in**
$\mathcal E$. This follows directly from the prescribed
edge differences in the integration. For $k=1$ the given
two different labels on singletons work.

For one of the two colors let $H$ be its sites arising as
extensions of members of $\mathcal E$. Each site of this
color outside $H$ has its entire closed Johnson neighborhood
in the same color. Any two such sites meet in at least
three points. Indeed if their intersection had size at most
two, the first would be at Johnson distance at most two
from the complement of the second. The two closed
neighborhoods about these latter centers have opposite
colors and must be disjoint.

Consequently, writing $M_3(2k,k)$ for the largest size of a
family with intersection at least three, taken as zero for
$k<3$, we have
$$
                |H|\ge\tfrac12\binom{2k}k - M_3(2k,k).       \tag{1}
$$
For $k=1,2$ the same neighborhood argument forbids even a
single omitted site, by comparing it with its own complement.
The complete intersection theorem
of Ahlswede and Khachatrian gives $M_3=1,5,26$ for $k=3,4,5$.
Explicitly, maximize the number of $k$-sets taking at least
$3+j$ points of a fixed $(3+2j)$-block over $0\le j\le k-3$.
The lists of counts are $(1)$, $(5,5)$ and $(21,26,21)$.

## Applying the product bound

Use $I$ for the pair containing color 4. Put $k=p+1$.
Each color-4 site counted in (1) can be combined with every
member of $\mathcal Y$ to give a distinct miss. The
[other binary factor](Exchange-Blocks.md#the-sharp-value-in-rank-five)
has size at least $D_2(6-k)$, the minimum number of misses
for two colors on $(6-k)$-sets of $2(6-k)+1$ points.

| $k$ | Bound (1) | Other factor | Product |
|---:|---:|---:|---:|
| 1 | 1 | 100 | 100 |
| 2 | 3 | 30 | 90 |
| 3 | 9 | 9 | 81 |
| 4 | 30 | 3 | 90 |
| 5 | 100 | 1 | 100 |

Only $k=3$ with both counts exactly nine needs attention.
In the first factor a color-4 triple with its whole closed
neighborhood in color 4 gives all ten triples of that color,
precisely the majority on this triple. Thus the members of
$\mathcal E$ are exactly the nine pairs with one point in
each of two triples. Indeed these and only these pairs see
both colors. The other factor of size nine has exactly this
same product structure by the linked equality argument on
seven points. Hence all four blocks are triples, and
[the nine further misses](Separated-Four.md#nine-further-misses)
give 90 as required.
