# Eighteen misses on a minimum cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Three intersecting families of five-sets on twelve points
leave at least **79** of the 792 five-sets uncovered.
The [construction with 90 misses](Odd-Split.md#a-sharp-loss-on-a-single-layer)
leaves eleven between the bounds. This result concerns ordinary
coverage. Point weights and repeated demand are separate.

## Reduction

Suppose at most 78 sites are missed. Keep just one color at
each covered site. On a perfect matching minimizing the number
$m$ retained among the misses we have $m\le\lfloor78\cdot8/33\rfloor=18$.
Use [complementary palettes](Cube-Extension.md#cube-palettes).
The cost $c$ counts forced misses. It may be strictly smaller
than $m$.

Use the [odd-side enumeration](Cube-Extension.md#listing-the-palettes)
with cutoff 18. When all sixteen local minima are positive,
some actual local cost is one, since their sum is at most 18.
Choose such a pair as origin, taking the doubleton end as
before. At the other pairs use the actual local minima as
lower bounds, allowing all larger costs within the cutoff.
When a local minimum is zero use the original normalization,
which does not require the actual cost there to vanish.

Four empty palettes cost at least 20. From two or three
empties [replacing one by a singleton](Cube-Extension.md#listing-the-palettes)
and complementing at the opposite vertex saves at least two.
Every assignment with one empty palette costs at least 15
by the enumeration. Thus three are impossible and two could
only arise by restoring a second empty palette to a one-empty
assignment of cost 15 or 16. Try every nonempty proper vertex
as the restored empty palette and make its opposite full.
This test respects all the earlier normalizations since it
tries every vertex after relabeling the one-empty assignment.
No restoration has cost at most 18.

## Excluding every extension

Use the [outside pieces](Cube-Extension.md#packing-forced-losses-among-the-600-other-sites),
[charges for multiple witnesses](Seventeen-On-Cube.md#multiple-witnesses)
and [second matching](Seventeen-On-Cube.md) as in the proof
through cost 17, now with total budget 78. The extra tests
in the [replay](cube_extension.cpp) are the following.

1. For $F$ the currently known $c$ misses on the cube, put
   $s=24\cdot78-99c-3W(F)-S(F)$. [Simultaneous re-pairing](Simultaneous-Pairings.md#the-signed-counts)
   excludes $s<0$. Otherwise at most
   $\min(18-c,\lfloor s/54\rfloor)$ more cube misses are
   possible. Use this smaller allowance everywhere, and also
   [charge the pieces containing one full pair](Simultaneous-Pairings.md#combining-with-forced-outside-losses).
2. [Integer prices](Cube-Prices.md#averaging-before-using-the-restrictions)
   give a lower bound even if further cube sites are missed.
   The replay only tries them at the root with allowance at
   least three. Skipping a valid exclusion cannot remove a case.
3. Each required set of witnesses branches by its *first*
   omitted witness. Earlier witnesses in that order stay
   confirmed in that child. Their exclusions cannot be lost.
   If the packing cannot close or branch, [change the point
   order](Simultaneous-Pairings.md#changing-the-order-of-the-packing)
   and transport both the confirmed and deleted sets.
   Exhausting the permitted orders counts as unresolved.
   Every child decreases the remaining cube allowance from
   $18-c$ by one or more.

## Replay

Use [the source](cube_extension.cpp), [price reader](cube_prices.hpp)
and [integer table](cube_prices.txt) at `c0b66e5c4`.
The completed run used the same preprocessed program up to
source locations, whitespace and the table path, with identical
table contents. Run here with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -DPROVE_79 cube_extension.cpp -o /tmp/proof79
leancap-run /tmp/proof79
~~~

The completed assignments are counted after the odd-side
normalizations. They need not be distinct orbits. The last
column is included in the preceding one.

| Cost | Complete | One empty |
|---:|---:|---:|
| 10 | 267 | 0 |
| 11 | 794 | 0 |
| 12 | 7,826 | 0 |
| 13 | 39,123 | 0 |
| 14 | 270,087 | 0 |
| 15 | 1,751,544 | 5,464 |
| 16 | 12,481,069 | 22,406 |
| 17 | 70,463,786 | 191,882 |
| 18 | 325,906,259 | 1,259,552 |

The numbers of calls by number of additional deleted witnesses
were $410920755,366009,297060,252656,92370,2734,0,0,0$.
There were 1,135 price exclusions. Eight calls at cost 16 and
eight at cost 17 required another order, using 43 attempts
altogether. The final counts were **zero two-empty assignments
and zero unresolved calls**. This excludes the supposed coloring.

The [cutoff at eighteen](Simultaneous-Pairings.md#a-cutoff-at-eighteen)
allows the same list of assignments through total budget 81.
The outside tests need to be run with the new budget before
inferring any stronger result.
