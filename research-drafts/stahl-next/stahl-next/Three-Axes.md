# Odd walks and the three-coordinate case

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A minimum cube using three coordinates

Partially color the five-sets on twelve points with three colors,
properly on disjoint sets. Write $L$ for the number of uncolored
sites. Choose a perfect matching $M$ retaining as few uncolored sites as
possible, where retention means containing no matched pair.
Use [complementary palettes](Cube-Extension.md#cube-palettes) on
its six-dimensional cube. Each site retained by $M$ is a cube edge
and can only use colors in the intersection of its endpoint palettes.

**If the palettes depend on at most three coordinates then
$L\ge90$. If three coordinates are essential then $L\ge91$.**
These are hypotheses on the existence of one such palette
assignment at one minimizing matching. In particular unused
palette entries are allowed. The proof combines a short
classification with integer certificates. It gives a test for
any number of coordinates.

### Which patterns need checking?

Assume $L\le90$. Then $M$ retains at most
$\lfloor 90\cdot8/33\rfloor=21$ misses by averaging.
On the three-coordinate cube each edge lifts to eight edges,
so at most two can have empty palette intersection. In particular
there is no empty palette, since this would lose three incident
edges already, and so none is full.

Use the [cyclic palette list](hexagon.md#complementary-palettes)
with indices 0 through 5. Opposition adds three modulo six.
The four odd vertices, in bit-mask order $1,2,4,7$, determine
the rest and admit all permutations. Indeed even translations
and coordinate permutations act faithfully on them and have
order 24. Color permutations induce all permutations of the
singleton entries, and translation by the all-ones mask
complements every palette. Together these operations give all
rotations and reflections of the hexagon without restricting
the permutations of the odd vertices.

Run over multisets of four labels, minimizing lexicographically
over rotations and reflections. Assign the sorted list to the
odd vertices, fill the opposites and count the forced losses.
The only survivors are

| odd list | full list in order $0,\ldots,7$ | essential coordinates |
|---|---|---:|
| 0024 | 10052334 | 3 |
| 0124 | 10152434 | 3 |
| 0134 | 10103434 | 2 |

The last case is covered by [two coordinates](Two-Axes.md#all-palettes-on-at-most-two-axes).
We exclude the other two even at 90.

## A certificate for fixed palettes in any number of directions

The vertices of a conflict graph are the events $(S,i)$ that
site $S$ takes ordinary color $i$. Adjacency means distinct
colors at the same site or the same color on disjoint sites.
The true events form an independent set. On any closed walk
$W$ of length $q\ge2$, at most $\lfloor q/2\rfloor$ visits
are true, counting repetitions. Denote this count by $a_W$.
An edge traversed in both directions supplies the usual pair
inequality. For odd $q$ the floor saves an extra half.

Let $m_N$ count misses retained at any perfect matching $N$. For any
positive integer $D$ and nonnegative integers $t_W,t_N$,
$$
 DL \ \ge\
 DL+\sum_W t_W(a_W-\lfloor |W|/2\rfloor)
                 +\sum_N t_N(m_M-m_N).                          \tag{1}
$$
Each term on the right is a constant or a sum of single-site
costs. Average this inequality over all permutations and flips
of the matched pairs outside the displayed coordinates. This
preserves the palette restrictions and minimality of $M$.
A site type records its exact chosen points on the displayed
pairs and the sorted occupancies of the other pairs. These are
precisely the orbits under the averaging group.

For each type **add** the coefficients at its sites for each of
the four possibilities, the three colors and a miss. The averaged
cost for the whole type is a convex combination of those four
sums, with coefficients the fractions using each possibility.
Take the smallest sum among the allowed choices, always allowing
a miss. Summing these minima and subtracting the walk constants
gives an integer lower bound for $DL$. No uniformity of the
actual coloring within a type is assumed.

## Replay and discovery

Use `python3 -B axis_walks.py`. The [checker](axis_walks.py)
verifies the classification and the [two certificates](three_axes.txt)
directly, with integer arithmetic.

| full list | $D$ | lower bound for $DL$ | matchings | length two | odd walks |
|---|---:|---:|---:|---:|---:|
| 10052334 | 41 | 3696 | 11 | 46 | 0 |
| 10152434 | 1000 | 90122 | 12 | 65 | 25 |

Both ratios exceed 90. Number the matched points $0,\ldots,11$,
using consecutive pairs from zero. Bit $j$ chooses the second
point of pair $j$ when set, and the first otherwise. A `C` line
specifies the palette string, repeated periodically through the
64 vertices, then $D$ and the asserted total. An `M` line has
a multiplier and six pairs in hexadecimal. A `W` line has a
multiplier and the successive vertices, each given by its
three-digit hexadecimal site mask followed by its color index
0, 1 or 2. The closing step is implicit.

For finding such certificates, relax each type to a probability
vector over its allowed choices and minimize the expected number
of misses subject to the comparisons and pair inequalities.
A violated odd walk can be found by giving each conflict edge
$uv$ length $1-p_u-p_v$, where $p_u,p_v$ are the current event
probabilities. These lengths are nonnegative. The length of a
closed walk is its number of steps minus twice the total event
probability along it. Thus an odd walk violates its inequality
exactly when its length in this metric is below one. Use the
double cover with a parity bit, finding shortest paths from one
copy of a vertex to the other. Repeat after adding the violated
walks, scale and round the dual coefficients, and evaluate (1)
afresh. The certificates require no optimality or rounding
assumption.
