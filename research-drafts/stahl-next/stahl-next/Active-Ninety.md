# Ninety misses with a private face at each active miss

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The sharp bound

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. For a missed set $C$ label each
pair of its seven exterior points by the color of the remaining
five exterior points, leaving a blank if those five are missed.
Call $C$ **active** if some triangle has all three colors.
A private face of $C$ is a four-subset of $C$ lying in no
other miss.

**If every active miss has a private face, at least 90 five-sets
are missed.** Inactive misses are unrestricted. There is no
restriction on the number of blank or tricolored six-sets or
on disjoint pairs of misses.

For equality take disjoint blocks of sizes $5,3,3$ and one
spare point. Color by any block in which the set takes a strict
majority, as in [the swap construction](Monochrome-Swaps.md#the-theorem).
The misses consist of the spare and $2,1,1$ points of the
blocks, giving $\binom52\cdot3\cdot3=90$. Removing the spare
gives a private face at each miss.

## One cube inequality

Use the [six-dimensional matching tests](Matching-Squares.md#an-exact-projection).
Write $m$ for the number of marks and $F$ for the number of
flagged opposite pairs. Take a set $A$ of vertices of diameter
at most four. Require all edges incident to $A$ to be marked
and unflagged, and each antipode of a member of $A$ to have a
marked incident edge. Write $e(A)$ for the number of internal
edges. Then
$$
                    m+\frac45F\ge32+|A|+\frac14 e(A).          \tag{1}
$$

Here is the full partition of the proof.

| Number of vertices in $A$ | Proof |
|---:|---|
| 0 | [Transverse prices](Transverse-Prices.md#result) |
| 1 | [Zero flags](Star-Zero-Flags.md#result) and [positive flags](Star-Flags.md#result) |
| 2 | [Two stars](Star-Groups.md#completing-the-two-star-bound) |
| 3 | [Three stars](Star-Groups.md#completing-the-three-star-bound) |
| 4 | [All four-tip shapes](Star-Shapes.md#result) |
| 5 | [Constant coordinate](Star-Density.md#five-stars-in-a-common-slab) and [all other shapes](Star-Shapes.md#result) |
| At least 6 | [Density and projection](Star-Density.md#the-refined-weight-for-six-or-more-stars) |

These tests include the price of the **internal edges**. For
example the two stars may be adjacent. The projection along
their common edge has [a stronger price bound](Shared-Star-Axes.md#a-four-unit-saving-on-the-axis).
The small cases above give the formula generators, parameter
ranges and ordered RUP checks for the finite exclusions.

## From the cube to misses

Let $M$ be the set of misses and $G$ the active subset.
An [odd private component](Cone-Squares.md#active-misses-already-occur-in-private-components)
already gives 90. Otherwise use the [common-color marking](Tricolor-Price.md#one-common-color-and-the-incidence-bits)
and [exclusive flag averaging](Exclusive-Flags.md#averaging).
The [distance-five deletion](Separated-Stars.md#distance-five-needs-an-isolated-vertex)
gives exactly the diameter hypothesis in (1). Use line four
of the [five row bounds](Separated-Stars.md#the-five-row-bounds),
with $t=17/50$. The largest charge at an inactive miss is
$6086/600$, attained in the row with two special vertices.
Thus
$$
      2772=\frac{693}{8}\,32
      \le 21|M|+\frac{6086}{600}(|M|-|G|),
$$
or
$$
                      18686|M|-6086|G|\ge1663200.              \tag{2}
$$
But $18686\cdot89=1663054$. This proves the sharp bound.
Moreover at equality either there is an odd private component
or there are at most three active misses.

A counterexample to the unrestricted bound must therefore have
an active miss for which **every** choice of a deleted point
can be replaced by an exterior point to give another miss. This
is the remaining obstruction in this argument. The conclusion
concerns ordinary three-color coverage. Counting lost marked
incidences is a separate problem.
