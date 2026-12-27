# Three representatives per color at rainbow four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Take a proper coloring of the five-sets of twelve points with
four colors. Call a four-set rainbow when all four colors occur
among its eight extensions by one point. A profile is the list
of the four multiplicities, in decreasing order.

**If no rainbow four-set has more than three representatives
of any color, every color occurs on at least 90 sites.**
Thus for a partial proper three-coloring with intersecting
misses to beat 90, marking the misses with the fourth color
must give a rainbow four-set of profile $4211$ or $5111$.
This is a condition at rainbow four-sets only. For example
it permits a four-set with all eight extensions missed.

If there is a balanced four-set, use the
[balanced theorem](Balanced-Neighborhood.md#the-theorem).
There is at least one rainbow four-set by
[interlacing parity](rainbow-pairs.md#theorem), since four
colors automatically satisfy the local bound there for twelve
points. The remaining profiles are $3221$ and $3311$. Take
as reference $A$ a vertex with **lexicographically largest**
profile $s$. The distinction matters. With $s=3221$ we may
enforce that profile at every rainbow four-set. With $s=3311$
we must also allow $3221$.

## A word for each interior point

Label the ground from 0 to 11. Take $A=\{0,1,2,3\}$.
The remaining points are consecutive parts $P_i$ of sizes
$s_i$, in color order. For each choice $t$ of one
representative $t_i$ in each $P_i$, write $B_t$ for the four
remaining exterior points. For all $i$, the color of $B_t+t_i$
is $i$ by disjointness from the three competing witnesses
at $A$. The four unknowns at each $B_t$ form four words
$$
                f_x(t)=c(B_t+x),\qquad x\in A.
$$

When $f_x(t)=i$ and $f_x(u)=j\ne i$, we must have $t_i\ne u_i$
or $t_j\ne u_j$. Indeed at $B_t$ we may now take $x$ instead
of $t_i$ as a representative of color $i$. Reversing the
construction forces $A-x+t_i+t_j$ to have color $j$. With
both representatives unchanged, the other return would force
color $i$ on that same site.

The [checker](limited_rainbows.cpp) generates words directly
by this pairwise restriction. Sort the four words, permuting
the interior points. The remaining symmetries are permutations
of the eight exterior points carrying parts to parts, acting
also on the color names by their induced permutations. Use
the least sorted quadruple in each orbit. A prefix of it
must also be least because resorting with the remaining
words cannot increase the first entries. Reject any prefix
with a possible word image smaller than its first word.
Otherwise it suffices to compare the images that move some
word to that first word, as in the
[balanced enumeration](Balanced-Neighborhood.md#four-functions-on-a-cube).

## Propagating the maximum profile

Start with all four colors possible at every site. Set the
colors of extensions of $A$, then introduce the words one at
a time. Every forced color is immediately deleted from all
disjoint sites, recursively processing new singletons. An
empty list is impossible. In particular $B_t+t_i$ is already
forced when we start the words.

On any rainbow four-set the four **sorted partial counts**
can only increase coordinatewise as more values are fixed.
Thus a sorted vector larger than $s$ lexicographically is
impossible. The vector $(2,2,2,2)$ is impossible too, as
it exhausts the eight extensions. During the prefix search
apply this rule to the $B_t$, using the four representatives
and all known interior values. After four words, scan every
four-set on which all four colors have already been forced
at least once. Delete any candidate on an unresolved site
which alone would violate the rule. Propagate as above and
repeat the scans until stable. This operation may use
rainbow members outside the original component.

For sites with any fixed two-element list, take connected
components under disjointness. An odd cycle is impossible.
Otherwise credit each of these two colors the smaller side
of each component, in addition to its forced sites. This
is the [binary count](Balanced-Neighborhood.md#checking-the-counts).
If a lower bound is still below 90, branch at an unresolved
site, trying **all** its remaining colors, and repeat the
propagation and counting. The heuristic favors sites on
rainbow four-sets with few unresolved extensions. No branch
is accepted for having reached a search limit. A fully
colored board with any count below 90 would fail the
assertion requiring an unresolved site.

## Replay

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra limited_rainbows.cpp -o /tmp/limited-rainbows
leancap-run /tmp/limited-rainbows
~~~

The four prefix counts are after symmetry, propagation and
the tests at $B_t$. The scan column counts entire quadruples
rejected by the subsequent scans. In the split column are
those still requiring a choice after the binary count.
Calls include the starting node of each such recursive tree,
and exclude assignments failing immediately on singleton
propagation.

| $s$ | Words | Symmetries | Prefixes of lengths 1 to 4 | Scan | Split | Calls | Largest tree |
|---|---:|---:|---|---:|---:|---:|---:|
| 3221 | 1,284 | 48 | 65, 14,131, 8,087, 1,207 | 1,181 | 5 | 15 | 3 |
| 3311 | 1,006 | 144 | 29, 5,338, 99,566, 51,935 | 51,857 | 30 | 202 | 52 |

Every branch gives a contradiction or at least 90 sites
of each color.
