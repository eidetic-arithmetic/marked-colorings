# When the number of rows exceeds the weight by three

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Continue from the [one-column reductions](One-Column-Blocks.md#replay)
on $l\ge13$ points with $t=a+3$ prescriptions and $a\ge2$
units of residual weight. Thus there are $z=l-8$ other names.
**There must be a prescribed pair.** If there is exactly one
pair and all other rows have size four with exact incidences,
that case too is impossible.

## The small excess

Let $s$ be the total excess over $1+e_y$ incidences at each point
$y$, and let $h$ be the number of prescribed triples. When there
are no pairs, the [budget table](Upper-25-Quartic-Budget.md#result)
gives
$$
              s\le1\quad\text{or}\quad s+h\le5 .
$$
Keep a unit of weight at a point $v$. Use the
[local payments](One-Column-Blocks.md#paying-locally-at-every-point)
elsewhere and for the other units at $v$. If any triple contains
a marked point, arrange that one such triple is erased. Indeed
at least two units were available so one can be spent there
before choosing which to keep.

For ordering purposes replace each occurrence of $v$ in a remaining
prescription by a fresh private point. We have triples and
four-sets with overlap at most $s$, where overlap counts all
occurrences of a point after its first. An order with three
consecutive points in each row suffices. On removing the private
points from the order a row originally through $v$ retains two
consecutive points. The [one-mark price](Alternating-Window.md#theorem)
requires $l-7$ names on sites receiving no prescription, a
contradiction.

## Ordering the rows

Shorten any four-set meeting another row to a triple by deleting
a shared point from that four-set. Repeat until no such four-set
remains. Each step lowers the overlap by one, so in the second
case the number of triples plus the remaining overlap is at most
five. Put the isolated four-sets aside.

If the overlap is at most one, order any two meeting triples
end to end with the common point between their private pairs.
Otherwise consider any connected component of $m$ triples,
joining rows that meet. Its overlap is at least $m-1$. Thus
$m\le3$. For two triples put the intersection between the private
parts. For three there are exactly two overlaps. If two distinct
points are shared, the rows form a path. Put the two shared
points at opposite ends of the middle triple and append the
outer private pairs there.

It remains that the three triples share one common point $c$
and are otherwise disjoint. There are no other triples since
the full allowance of five is used. If one of these triples
came from a four-set, restore the deleted point to that row
and remove $c$ from it instead. Now two triples share just $c$.
The changed triple can meet at most one of these two, in the one
restored point. If it meets an isolated four-set instead, these two
rows form a separate component with one overlap. This gives the
required order in all these cases.

Finally, if the three triples were original then $h=3,s=2$ and
none is marked by our choice of payments. The remaining four-sets
were never shortened and are disjoint off $v$ from these triples
and one another. Apply the [three triples through a common
point](Alternating-Window.md#three-triples-through-a-common-point)
directly. This proves the pair requirement.

## One pair among four-sets

When $s=0$ all the remaining rows are disjoint away from $v$.
If the pair contains a marked point, spend a unit on its
prescription before choosing the retained mark, and apply the
ordinary three-consecutive condition. Otherwise put the pair first,
then all the other blocks consecutively. Use the [first-pair
version](Alternating-Window.md#a-forbidden-first-pair-instead).
This proves the second assertion.

## Replay

The script [opposite_intervals.py](opposite_intervals.py)
checks the excess inequalities and prints the remaining numerical
counts. These are necessary tests at a single deficiency, so a
surviving row need not extend to an actual cover.

The original 218 rows at `976fc47dc` lose 48 with no pair and
two with one pair. Combining instead the [center restrictions](Upper-25-Center-Restriction.md#compatibility-between-prefixes),
[order seventeen](Seventeen.md#theorem), [shortfall](Upper-25-Shortfall.md#theorem)
and stable tests at `0e9ea23cb` gives 121 rows before the interval
test. Eleven have $t=a+3$ and no pair, leaving 110. Run
`leancap-run python3 -B opposite_intervals.py` for both counts.
