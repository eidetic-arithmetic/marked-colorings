# Short lists when a common triple fails

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be an intersecting family of five-sets on $n=14,15$
points. Put $L=\binom{n-1}4-|F|$. Choose any maximum-degree
point and call the members missing it exceptions. Assume $F$
does not lie in a triangle, meaning that no three points meet
every member in at least two points.

**Either the exceptions have a common triple or the following
bounds hold.** Use any applicable row.

| $L$ at most on fifteen | $L$ at most on fourteen | Alternatives without a common triple |
|---:|---:|---|
| 289 | 170 | At most three exceptions |
| 309 | 184 | At most four, or a four-set in all but at most one |
| 329 | 198 | At most five, or a four-set in all but at most two |

In particular on fifteen, at charge at most $304$ a nontriangle
has a triple missing at most one exception by the
[triple bound](wide-fifteen.md#theorem). Unless the triple is
common we can choose between this description and the second
row here. At charge at most $329$ we can do the same with two
outliers and the third row. The two descriptions need not use
nested traces. Either description still covers the surviving
exceptions after deleting any points.

## Proof

Write $g$ for the number of exceptions.
The [fifteen-point theorem](wide-fifteen.md#theorem) gives
a common triple from $g=21$ at charge at most 329.
The [fourteen-point theorem](wide-fourteen.md#theorem) does
so from $g=12$ at charge at most 198. This uses the exclusion
of families in triangles in both statements.

For each remaining length above the stated individual bound,
use the [prefix test](thirteen.md#small-exception-lists) on
$n-1$ points. An exception forbids the four-sets disjoint
from it at the chosen center. The union of forbidden four-sets
has size at most $L+g$. Order the exceptions greedily with
greatest possible new forbidden count among the remaining ones.
The test extends by one site in each orbit under permutations
within the cells of equal previous memberships. It retains only
candidates intersecting the prefix and satisfying the previous
greedy bounds and the limit on the union.

Require a common triple, allowing the alternative with $b=1,2$
outliers in the last two rows. Try each four-set of each of
the first $b+1$ entries since one of these entries must contain
the four-set. If the entire pool together with the prefix admits
a description then so does every completion, so the test can
stop on that branch. Run `leancap-run python3 -B short_tails.py`
after the two cited checks.

| $n$ | Lengths tested | Charge | Prefixes |
|---:|---:|---:|---:|
| 15 | 4–20 | 289 | 874 |
| 15 | 5–20 | 309 | 3369 |
| 15 | 6–20 | 329 | 53373 |
| 14 | 4–11 | 170 | 454 |
| 14 | 5–11 | 184 | 1773 |
| 14 | 6–11 | 198 | 9952 |

All comparisons give the required descriptions. No maximality
is needed.
