# One or two traces beside lists of four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On twelve points prescribe a list of $q$ four-sets and a list
of $h$ arbitrary five-sets. Repetitions in either list count
with multiplicity. Also prescribe the traces in the table, where
$P$ means a pair and $T$ a triple. Some perfect matching contains
an edge inside **each trace** and retains **at most nine entries**
from the five-sets and the extensions of the four-sets together,
provided $h$ is at most the indicated number. Here a matching
retains a set if it contains no edge of the matching. Count all
eight extensions for each occurrence of a four-set.

| Traces | $q=0$ | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| None | 41 | 36 | 30 | 25 | 18 | 13 |
| $P$ | 26 | 21 | 15 | 9 | 7 | 2 |
| $T$ | 33 | 28 | 21 | 15 | 11 | 7 |
| $P,T$ | 17 | 12 | 7 | 2 | — | — |
| $T,T$ | 23 | 16 | 11 | 7 | 3 | — |
| $T,T,T$ | 11 | — | — | — | — | — |

The integer nine is useful because saving one color on twelve
points at rank five, **with any marks**, requires
[ten losses on every matching](ten-losses.md#theorem). For
example, two classes at a unit mark may each have many exceptions
containing a triple. After deleting the mark and the two classes
we can still absorb four additional lists through four-sets
and three individual exceptions.

## Choosing a pool

With no traces and no four-sets a uniform matching retains
each five-set with probability $8/33$. For the other entries
of the first and last rows use the
[uniform frequencies](no-surplus.md#mixed-prescriptions-on-twelve-points)
and the [refinement for four and five four-sets](six-centers.md#arbitrary-sites-beside-four-or-five-quadruples).
The maximum retention probability on a suitable pool hitting
all prescriptions except the individual five-sets is strictly
less than $6/H$, with $H=22,18,15,11,8$ for the first row at
$q=1,\ldots,5$ and $H=7$ for the last. Use $6h\le10H$.

For the middle four rows use [mixed_lists.cpp](mixed_lists.cpp).
Pair the least remaining point with each partner in turn,
giving 10395 matchings. For each trace and four-set configuration
let $B_i$ consist of those matchings hitting all traces and
retaining exactly $i$ of the prescribed four-sets. A retained
four-set has just four retained extensions, using one of the
two unused pairs. Thus for any subset $I$ of $\{0,1,2\}$ it
suffices that
$$
 h \max_F |\{M\in\bigcup_{i\in I} B_i:M\text{ retains } F\}|
        <\sum_{i\in I}(10-4i)|B_i|,
$$
where $F$ ranges over all five-sets. Indeed sum the entry
counts over the pool. The checker finds such a subset in every
case. It also accepts directly if some $B_i$ is nonempty and
$h<10-4i$.

Run `leancap-run bash replay-mixed-lists.sh`. The checker
uses [canonical lists](six-centers.md#counting-perfect-matchings)
of four-sets in nondecreasing mask order, allowing equal
consecutive masks. Then append each trace in the given order,
trying every choice of its size in each cell of points with
the same memberships in all previous sets. Choosing the lowest
bits in each cell suffices by symmetry. These are the numbers
of lists and comparisons.

| $q$ | Lists | $P$ | $T$ | $P,T$ | $T,T$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 3 | 4 |
| 1 | 1 | 3 | 4 | 29 | 46 |
| 2 | 5 | 36 | 59 | 865 | 1683 |
| 3 | 30 | 452 | 911 | 22979 | 53748 |
| 4 | 317 | 8152 | 19481 | — | 1885215 |
| 5 | 5621 | 208645 | 565945 | — | — |
