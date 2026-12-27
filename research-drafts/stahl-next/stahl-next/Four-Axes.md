# Four essential coordinates at a minimum matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Odd walks and a split at one site](Four-Walks.md#the-theorem)
now exclude all five remaining patterns.

## The remaining patterns

Suppose a partial proper three-coloring of the five-sets of twelve
points leaves at most 89 misses. At a perfect matching retaining
as few misses as possible, take [complementary palettes](Cube-Extension.md#cube-palettes)
depending on exactly four essential coordinates. Then, up to
permuting the colors and the four pairs and flipping either end
of any pair, the palette string must be one of

| string | forced misses |
|---|---:|
| 0001011254434333 | 12 |
| 0015152415242433 | 12 |
| 0000111254443333 | 16 |
| 0001012255434333 | 16 |
| 0001514251424333 | 16 |

We use the [bit order and color convention](Three-Axes.md#replay-and-discovery)
of the three-coordinate certificates. Repeat the string four
times. An essential coordinate is one whose flip changes the
palette somewhere. [At most three essential coordinates](Three-Axes.md#a-minimum-cube-using-three-coordinates)
are already excluded. The table is a necessary condition, with
no claim that the remaining patterns are realizable.

## Counting the patterns

Each missed site is retained by a fraction $8/33$ of all matchings,
so the minimum retains at most 21. Each four-cube edge with
disjoint endpoint palettes forces its four lifts to be missed.
Also each empty palette forces four misses along the remaining
two coordinates, from the four edges of the two-cube over that
vertex. This counts all forced misses once.

An empty palette therefore costs 20 including the four incident
base edges. Two empties cost at least 36 since they share at most
one base edge. With one empty palette put it at the origin.
Without any, all palettes are proper by opposition. Put a singleton
at the origin and rename its color to zero. In both cases the other
seven labels in the first half of the string range from 0 to 5.
Complete the string by opposition, indices 6 and 7 denoting empty
and full respectively. Discard above 21 forced misses, and keep
the lexicographic minimum under the stated symmetries. This gives
the following counts.

| essential coordinates | 12 | 16 | 20 |
|---|---:|---:|---:|
| 2 | 0 | 1 | 0 |
| 3 | 0 | 2 | 0 |
| 4 | 2 | 14 | 29 |

For 40 of the 45 patterns in the last row, the
[certificates](four_axes.txt) give $DL>89D$ by the
[integer walk and matching inequality](Three-Axes.md#a-certificate-for-fixed-palettes-in-any-number-of-directions).
Each one uses only walks of length two, so the conflicts are
ordinary pair inequalities. This excludes all 29 patterns forcing
20 misses and 11 of the 14 forcing 16.

Run `python3 -B four_axes.py` with assertions enabled. The
[checker](four_axes.py) enumerates the palettes, verifies every
certificate by [orbit sums](axis_walks.py), and compares the
remaining list exactly with the five strings above.
