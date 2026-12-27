# Paying an inactive row from its disjoint neighbors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Seven disjoint partners

Take a partial proper three-coloring of five-sets on twelve
points. Assume every six-set contains a colored site, and every
[active miss](Cone-Squares.md#active-misses-already-occur-in-private-components)
has a private four-face. At a miss $C$, label each exterior pair
by the color on the other five exterior points when colored, or
leave the pair blank at a miss. Thus activity means some triangle
has three different edge labels. Write $d(C)$ for the number of
blank pairs, the number of misses disjoint from $C$.

**There are at least 90 misses if each inactive miss sees all
three edge labels and has $d(C)\le7$.** The first requirement
holds automatically at maximum coverage, since a missing label
could be assigned to $C$. In fact both requirements are used
only to bound the price paid at a single row, so exceptions can
be included in an average as below.

Write $L_i$ for the set of labels incident to exterior point $i$.
Every $L_i$ has size one or two since it is the palette on the
six-set complementary to $C+i$. Define two counts on blank
pairs $ij$.

* $z(C)$ counts pairs with $L_i,L_j$ different singletons.
* $p(C)$ counts pairs with $L_i,L_j$ different doubletons.

Let $w(C)$ be the [matching winding cost](Matching-Winding.md#the-weighted-bound).
**For every $t\ge0$, if there is no odd private component,**
$$
     21|M| + \sum_{C\text{ inactive}}\bigl(w(C)+t(z(C)-p(C))\bigr)
                        \ \ge\ \frac{693}{8} b_6.             \tag{1}
$$
This requires neither saturation nor a bound on disjoint partners.
In fact any pair counted by $p(C)$ gives a pair counted by $z(D)$
at the opposite miss $D$. At $D$ the two incident palettes are
the palettes on $C+j,C+i$, forced to the two distinct singleton
complements. The miss $D$ is inactive because the palettes
on $D+i,D+j$ are doubletons, impossible at an active private miss
by the [transversal comparison](Cone-Squares.md#active-misses-already-occur-in-private-components).
This transfer is injective on directed pairs, proving the sign
of the correction. Use all active misses as the closed collection
in the matching bound.

For $t=2$ the summand is at most six under the stated conditions,
as proved below. Since $b_6\ge28$ by the
[price argument](Curl-Pressure.md#result), (1) gives
$27|M|\ge2425.5$, or $|M|\ge90$. An odd private component gives
90 directly by the [signed-pair theorem](Signed-Pairs.md#the-result).

## Rows of price zero

When all three edge labels occur and $d(C)\le7$, we have
$z(C)\le3$. Group the points with singleton $L_i$ by label.
Every cross pair between these groups is blank.

With three nonempty groups a remaining point misses every edge
to at least one group, since it sees at most two labels. If
there are at least four grouped points, the blank count is at
least eight. Indeed for $k\ge4$ grouped points the cross count
is at least $2k-3$ by taking sizes $k-2,1,1$, with $7-k$
further blanks. With at most three grouped points $z\le3$.

With two groups of sizes $a\le b$, an edge of the third label
needs two ungrouped points. Each must miss one whole group,
so $a+b\le5$ and $ab+2a\le7$. The only possibility with
$ab\ge4$ is $(1,4)$. But then both remaining points must miss
the smaller group, making its lone vertex isolated. This is
impossible. With one group or none $z=0$.

The same argument gives $z\le9$ if $d\le11$. For three groups,
$k\le5$ gives at most eight cross pairs. For $k=6$ and more
than nine cross pairs there are at least eleven, with one further
blank. For $k=7$ every group needs size at least two to avoid
isolated vertices, giving sixteen cross pairs. For two groups
$ab\le6$. Finally $z\le16$ without either requirement, by
balancing three groups on seven points.

## Rows of positive price

Here are the maximum values of $z-p$ in the inactive row test.
No saturation is required. Dashes mean no instance. The last
column counts the assignments in the test, before dividing out
any symmetries within color classes.

| $d$ at most | $w=1$ | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | Assignments |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 6 | – | – | – | 0 | -1 | – | – | -2 | – | 328,960 |
| 7 | – | – | 1 | 0 | 0 | – | -2 | -1 | – | 1,405,616 |
| 11 | – | 4 | 4 | 2 | 0 | 1 | -2 | -1 | -8 | 16,087,412 |
| 21 | – | 4 | 4 | 2 | 0 | 1 | -2 | -1 | -8 | 19,115,884 |

There is no cost above nine. At $d\le7$, adding twice the table
entry to $w$ gives at most six, finishing the proof.

For the [finite check](winding_rows.cpp), give $i$ a color $a_i$
from the palette on $C+i$. All three vertex colors must occur
for positive $w$. After relabeling vertices and colors the parts
are $511,421,331$ or $322$. Take each of the $2^{21}$ possible
sets of blank pairs, skipping isolated vertices in the labeled
graph. A triangle with all three vertex colors would force three
different edge labels, so exclude it. For distinct vertex colors
at $i,j$, count common labeled neighbors with the third vertex
color and with either of the first two colors. Their minimum
is precisely this pair's contribution to $w$. At a labeled
pair the third-color count is zero, so the extra zero in the
winding list has no effect. Equal vertex colors always give
zero. For a positive total, fill in every edge label. Across
vertex colors it must be the third color and within a class
it has two possibilities. These are all the cases needed.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra winding_rows.cpp -o /tmp/winding_rows
leancap-run /tmp/winding_rows
~~~

## What any further cube bound would give

Keep six-set coverage and private faces at active misses.
With no restrictions whatsoever on inactive misses use
$t=8/17$. Every summand in (1) is at most $128/17$ by the last
row and $z\le16$ at price zero. Consequently
$$
                    485|M|\ge 17\cdot693b_6/8
$$
unless a private component already supplies 90. Thus **there are
at least 86 misses** under these assumptions. A bound $b_6\ge30$
would give 90 here.

For $d\le11$ at inactive misses, requiring all three edge labels
only on zero-price rows, $t=4/5$ gives a summand at most $36/5$.
Here $b_6\ge29$ would suffice for 90. For $d\le6$ at inactive
misses with the same label requirement, $t=8/5$ gives a summand
at most $24/5$. In this case a coloring with fewer than 95 misses
already requires an odd private component since
$94\cdot(21+24/5)=2425.2$.
