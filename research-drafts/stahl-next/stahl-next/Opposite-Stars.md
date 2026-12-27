# What goes wrong at five disjoint partners

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The only shape at the threshold

Take the [test on labeled pairs](Unrestricted-Rows.md#a-test-on-labeled-pairs)
at an inactive miss $C$. Suppose at most five pairs are blank,
corresponding to at most five misses disjoint from $C$.
Every blank pair has a common labeled neighbor since blocking
all five other points would cost five further blanks.

**If the closed-walk test fails, the blank pairs are exactly
the edges of two vertex-disjoint stars covering all seven
points.** Write their centers as $s,t$ and their nonempty
leaf sets as $X,Y$ respectively. On every choice $x\in X$,
$y\in Y$, the four colors
$$
                      a_s,a_t,a_x,a_y
$$
use all three colors and satisfy $a_s\ne a_x, a_t\ne a_y$.
Conversely on this shape that color test for even one such
choice implies failure. For a one-edge star either endpoint
can be designated the center.

Hence with the usual assumptions of six-set coverage and active
privacy, if each inactive miss has a point in all disjoint misses
or has at most five disjoint misses, then fewer than 90 misses
require this specific two-star configuration with the indicated
colors. A common point gives a universal labeled neighbor, so
every closed walk there splits into triangles.

## Proof

Use the bit on labeled pairs indicating endpoint colors 1
and 2 in either order. The sum on each labeled triangle is
zero. Otherwise its three vertex colors are distinct, forcing
the three pair labels distinct by disjointness and making $C$
active.

A shortest closed walk of odd bit sum is a simple chordless
cycle. A repeated vertex or a chord splits it into two shorter
closed walks of which one must be odd. A cycle of length $l$
needs $l(l-3)/2$ blanks to remove its chords, and each outside
point needs another incident blank to prevent coning this cycle
into triangles. With at most five blanks the only possibility
is length four, its two diagonals blank and exactly one blank
to the cycle at each of the other three points.

Write the two diagonals as $ij,pq$. Group each outside point
with the diagonal containing its unique blank neighbor.
All cross pairs between these two groups are labeled. Within
the first group, the sum of the bits from a vertex to $p,q$
is constant along every labeled edge by the two triangle
identities. This sum differs at $i,j$ by the odd cycle.
Thus no labeled path joins $i,j$ within the group. Outside
points attached by blanks to opposite ends of $ij$ would
give such a path since they are joined by a labeled pair.
All blanks on this side therefore form a single star.
The same argument applies on the other side.

The leaves on each side form a labeled clique. Replacing
one leaf by another in the alternating cycle $s,t,x,y$
preserves the bit sum by two triangle identities. Thus
the cycle is odd for all choices. On a four-cycle odd sum
requires every color pair to be traversed oddly often, hence
exactly once with one additional same-color step. This says
precisely that all three colors occur with the repeated one
at adjacent positions, as asserted.

## One colored site carries the obstruction

For a failing pair of stars the vertex bits in the
[closed-walk construction](Unrestricted-Rows.md#a-test-on-labeled-pairs)
can satisfy every labeled edge equation except $st$, with no
further exception. Indeed deleting $st$ leaves a clique on the
leaves and two centers each with its own labeled neighborhood
a clique. First integrate the bits on the leaf clique using its
triangles and then extend separately to each center, again
using the triangles. The omitted equation must fail by the
four-cycle.

Thus the triple equation can still be solved if the single
colored site $F=X\cup Y$ is admitted as an opposite endpoint
alongside the misses. Each four-face $F-r$ already occurs in
a miss disjoint from $C$, with exactly one of its extensions
by $s,t$ missed and the other colored. The graph theorem
requires actual misses as endpoints to apply its size bound
directly to the number of misses. The colored site is an
additional term to account for.
