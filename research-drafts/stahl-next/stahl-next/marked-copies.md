# Counting copies at marked Hilton–Milner centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) on $n\ge16$
points with $z$ positive weights, let $W-z\le1$. The following
bounds count **every copy** of each maximal Hilton–Milner class
at a marked center.

| $z$ | Maximum number of centers used here | Upper bound on classes |
|---|---:|---:|
| 6 | 1 | 3 |
| 7 | 2 | 3 |
| 8 | 3 | 6 |
| 9 | 4 | 7 |

The first two lines, including multiplicities, are the
[earlier center count](ordinary-paths.md#counting-classes-at-marked-centers).
For eight and nine use the bounds on distinct centers from
[complementary pairs](missing-pair.md#eight-positive-points)
and [a shortened column](nine-centers.md#theorem).

## Blocks and multiplicities

All marked centers are units and all their exceptions consist
of marks by [repair](repair.md#one-exception). At a fixed center
$x$ all exceptions agree. Otherwise exchange a unit of one
exception for $x$, preserving some point of the other exception.
Indeed the two exceptions meet in at least two points when
$z\le9$. The full palette must be unchanged, yet the other
class now serves the site.

Call the center together with its exception a block. As in
[exchange at a unit center](thin-three.md#six-point-blocks-of-unit-centers),
if the center $y$ of a different class belongs to this block,
its block agrees. Indeed the two exceptions meet. The class
at $y$ serves the exception at $x$, hence also its exchange
of $y$ for $x$. This last site must be the exception at $y$.
Consequently distinct blocks omit one another's centers.

Write $h_x$ for the number of copies at $x$. Deleting $j$ units
erases at most $2j-1$ colors when the remaining ground has
at least ten points. Otherwise the budget drops by $2j$ and
the restriction gives a smaller failure. Thus

* $h_x\le3$, by deleting $x$ and one unit of its exception,
* $h_x+h_y\le3$ for two centers in one block, by deleting them,
* $h_x=h_y=3$ is impossible for centers in different blocks.
  Delete both centers and a unit of their common leaves if
  there is one. For $z\le9$ the five-element exceptions
  both avoid $x,y$, so have at least three common points.

In particular a block with $j\ge2$ centers contributes at most
$j+1$ copies. A block with just one center takes its other
five points from the noncenters. Two such blocks cannot have
the same five points. Exchanging a unit of that common exception
for one center would lose the other class.

With eight marks and at most two centers there are at most five
classes. With three centers only five noncenters remain, so at
most one block has just one center. The partitions $3$ and
$2+1$ give respectively at most four and six classes.

With nine marks and at most three centers there are at most
seven classes, since at most one multiplicity is three.
With four centers again there are just five noncenters.
The partitions $4$, $3+1$ and $2+2$ give at most five, seven
and six classes respectively.

## Repetition on pairs of units

Suppose now **all** marks are units. As in the
[pair count](paired-marks.md#result) let $q_{ab}$ count classes
with transversal pair $ab$. Let $H$ count the marked
Hilton–Milner classes and $p$ their centers. Then
$$
 \sum_{a<b}(q_{ab}-1)_+\ge5(H-p),\qquad
 \sum_{a<b}(q_{ab}-2)_+\ge5(H-2p).
$$
Indeed these classes give $5H$ incidences on at most $5p$
pairs. When $z=7$ one can use
$$
 \sum_{a<b}(q_{ab}-1)_+\ge5H-9,\qquad
 \sum_{a<b}(q_{ab}-2)_+\ge H-2 .
$$
There are at most two centers. With two the
[blocks agree](seven-centers.md#result), so the pair of
centers belongs to all $H$ classes and only nine pairs
are available. With one center all five pairs have at
least $H$ incidences.
