# A minimum matching forces losses outside itself

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The [extended proof](Seventeen-On-Cube.md#theorem) raises
the unmarked lower bound here to **75**. The argument and
replay below record the earlier calculation through charge 16.

## Theorem

Three intersecting families of five-sets on twelve points miss
at least **70** sites. This is for ordinary demand, without marks.
The [90-loss construction](Odd-Split.md#a-sharp-loss-on-a-single-layer)
leaves a gap. The [44-loss bound](Matching-44.md#theorem) still
applies with arbitrary marks.

Here is a finite proof. The main point is to choose a perfect
matching with as few surviving misses as possible. A small loss
on its six-dimensional cube forces many color assignments, hence
losses outside the cube. Some of those additional losses are
also required on other matchings, and we will account for
the possible overlap.

## Cube palettes

Suppose at most 69 sites are missed and keep just one color at
every other site. For a perfect matching call the sites containing
no matched pair its cube. Each site belongs to a fraction
$192/792=8/33$ of the cubes. Choose a matching $M$ minimizing
the number $m$ of misses in its cube. Then
$$
         10\le m\le \lfloor 69\cdot8/33\rfloor=16
$$
by the [hexagon theorem](hexagon.md#theorem).

Label the two points of each pair by bits. A full choice of
one point per pair gives a cube vertex. Each cube edge is the
five-set fixed along it. Give each vertex the palette of colors
on incident edges. Opposite vertices have disjoint palettes,
so enlarge them to complementary subsets of the three colors.
A cube edge must be missed if the endpoint palettes are disjoint.
When their intersection consists of a single color, a covered
edge must use it. **We allow such edges to be missed.**
Write $c$ for the number of edges already forced missing by
the palettes. Filling all intersections gives intersecting color
classes on the cube by [complementarity](hexagon.md#complementary-palettes).
In particular $10\le c\le m$.

## Listing the palettes

First consider at most one empty palette. By flipping one
matched pair if necessary, take the empty vertex to have even
parity. The odd vertices then have nonempty proper palettes,
since opposite vertices have the same parity. Use the cyclic list
$$
          1,\quad 12,\quad 2,\quad 23,\quad 3,\quad 31
$$
with indices $0,\ldots,5$. Opposites differ by three. At an
even vertex, each neighbor with odd palette $Q$ contributes
to the cost of the even palette $P$ the amount
$$
     [P\cap Q=\varnothing]+[P\cup Q=\{1,2,3\}],
$$
accounting also for the opposite edge. Thus the sixteen pairs
of opposite even vertices count all forced misses once. For
fixed odd labels, minimize each local cost over all eight even
palettes. There are two cases.

1. **Some local minimum is zero.** Move that pair to the origin
   and its opposite by flipping an even number of matched pairs.
   A minimizing palette cannot be empty or full. Use the
   doubleton end of the minimizing choice as origin and rename
   the colors so that its index is 1. Its neighbors have labels
   $0,1,2$. Sort the neighbors by label. Write $r$ for the number
   of twos and $s$ for the number of zeros. Impose $s\le r$ by
   interchanging colors 1 and 2 as necessary. This normalization
   concerns **only the odd labels**. The actual origin palette
   may be any of the eight choices.
2. **No local minimum is zero.** All sixteen minima and all
   sixteen actual costs must be one, since $c\le16$. In
   particular each pair uses a singleton and a doubleton.
   At the doubleton end of the origin pair take the actual
   label 1. Five neighbors have labels in $0,1,2$ and the
   remaining neighbor has label 3 or 5. Make it 3 by interchanging
   colors 1 and 2. Put this neighbor last and sort the other five.

The remaining odd choices are the ten triples through coordinate
zero. For the fifteen even representatives of weight two, store
the counts of their already labeled neighbors as base-eight
digits. The sum of the local minima is a lower bound as odd
labels are added. In case 2 use at least one at every
representative and reject any final minimum of zero. Stop above
16. With the odd choices complete, keep the lexicographically
first triple-label vector under permutations of coordinates
preserving the singleton labels.

In case 1 further minimize $(r,s,\text{triple-label vector})$
over all allowed choices of origin and names. The function
`full_canonical` tries each even vertex as origin and all six
color permutations, which act on indices by $j\mapsto\pm j+b$
with $b$ even. Try every sorting of the singleton labels in case
of ties. All these transformations preserve the original problem
by relabeling points and colors. At every surviving odd labeling
try **all** even choices, subject to the normalization above and
total cost at most 16.

The resulting list has **no** labeling with an empty palette
and charge at most 14. In particular the case of a single empty
palette with such charge is impossible. This excludes multiple
empties through charge 16 as well. Four empty vertices require
at least $4\cdot6-4=20$ misses, since a triangle-free graph
on four vertices has at most four edges. With two or three,
replace one empty palette by a singleton and its opposite by
the complementary doubleton. Summed over the three choices,
the gain in covered edges from a neighbor with palette $Q$
is $|Q|-[|Q|=2]$, as in the
[hexagon argument](hexagon.md#complementary-palettes).
At least four neighbors are nonempty, so some choice decreases
the charge by at least two. Repeat down to a single empty
vertex to obtain a contradiction. This auxiliary replacement
is used only to exclude multiple empties.

## Packing forced losses among the 600 other sites

Call a cube edge with just one possible color a witness for
that color. Temporarily use every witness. On each outside site
forbid the colors of all disjoint witnesses. Pack the following
disjoint pieces in order.

1. Each site having no color left forms a one-site piece.
2. For each color, greedily pair disjoint five-sets among the
   sites with only that color left.
3. For the last test only, take unused sites as centers. For
   every color still allowed at the center, require an unused
   disjoint neighbor with only that color left. If all exist,
   keep the center and these neighbors together.
4. On the remaining sites try to cover them all, propagating
   singleton lists. A forced color removes that color at each
   disjoint site. Record the forcing site at each removal.
   When a site runs out of colors, take it together with every
   recorded reason on which the conflict depends, tracing the
   removals backwards. This gives another piece. Indeed if all
   its sites were covered, the same sequence of exclusions inside
   the piece would still force the conflict. Remove the piece
   and restart the propagation on unused sites with their
   original lists. Stop if there is no further conflict.

Every piece needs one loss as long as its witness constraints
are valid. The choices in the greedy packing do not affect this
implication.

At any point in the check we may already have required some
witnesses to be missed. Omit those from the witness list, add
them to the known misses, and now let $c$ count **all** known
cube misses. Put $h=16-c$. If $R$ consists of the remaining
witnesses actually missed, then
$$
                   |R|\le h,\qquad m\ge c+|R|.
$$
For any selected packing of $q$ pieces with union $U$, let
$d_e(U)$ count its sites disjoint from witness $e$. At most
$\sum_{e\in R}d_e(U)$ pieces can have lost their justification,
since pieces are disjoint. Hence a lower bound on the total loss is
$$
                 c+q-\sum_{e\in R}(d_e(U)-1).             \tag{1}
$$
For each cube edge there are exactly ten disjoint outside sites.
First use $9h$ as a bound on the sum, then take the $h$ largest
positive costs $d_e(U)-1$, padding by zeros.

## Re-pairing two coordinates

Use the first two kinds of pieces in (1). Fix two coordinates
$i,j$ of the matching. Among known cube misses selecting both,
count those selecting equal bits and those selecting unequal bits.
The two ways to re-pair the four points remove the respective
groups from the cube. Since $M$ minimizes the number of surviving
misses, at least the larger of these counts must enter from
outside. For either re-pairing the entering sites are the same.
They contain just one full matched pair, either $i$ or $j$, and
avoid the other pair.

Choose one actual miss from each piece still justified. Subtract
from the required entering count the number of pieces that could
pay it, namely all pieces having at least one entering site.
Sum the positive remainders over the fifteen coordinate pairs.
An outside site can enter for at most two pairs, since with one
full pair it omits two coordinates. Half the sum rounded up is
therefore a lower bound on further losses beyond those chosen.
Add it to (1). Counting even the unjustified pieces as possible
payments in these subtractions is safe.

## Any second matching

Use all four kinds of pieces. Try another matching $N$ and keep
only pieces lying wholly outside its cube. Write $q,U$ for their
count and union. Let $b$ be the number of the $c$ known misses
outside the cube of $N$. On that cube there are at least $m$
losses. Outside it, charge the $b$ known misses, any additional
missed witnesses outside that cube, and the retained pieces,
allowing for failed witnesses as before. This gives the lower bound
$$
 v-\sum_{e\in R} w_e,\qquad
 v=c+b+q,\qquad
 w_e=d_e(U)-1-[e\text{ lies outside the cube of }N].
$$
As before use the largest $h$ positive costs. If this fails to
exclude a total of 69 but $v\ge70$, then $h>0$ and at least
one omitted witness must satisfy $h w_e>v-70$. Choose a matching
with as few such candidates as possible and try each in turn
as a new known miss. The checker requires every open case to
supply such a branch.

## Replay

For the historical counts below use the [charge-16 checker
at `dfbc395f5`](https://github.com/Jason1649/Math/blob/dfbc395f5b57473e1fa522b285b84fb99210351e/research/marked-coloring-costs/stahl-next/cube_extension.cpp).
The [current checker](cube_extension.cpp) runs the
[charge-17 replay](Seventeen-On-Cube.md#replay).

```sh
git show dfbc395f5:research/marked-coloring-costs/stahl-next/cube_extension.cpp > /tmp/cube16.cpp
g++ -O3 -march=native -std=c++17 -Wall -Wextra /tmp/cube16.cpp -o /tmp/cube_extension
leancap-run /tmp/cube_extension
```

The charge-16 checker uses no external solver.
After the symmetry reductions it checks 14,550,710 complete
assignments. It tests 2,567 further cases with one witness
declared missed and 1,106 with two. Each row below counts the
odd choices by the minimum charge over even palettes, and the
complete assignments by their actual charge.

| Charge | Odd choices | Complete assignments | With an empty palette |
|---:|---:|---:|---:|
| 10 | 19 | 267 | 0 |
| 11 | 19 | 794 | 0 |
| 12 | 127 | 7,826 | 0 |
| 13 | 371 | 39,123 | 0 |
| 14 | 1,505 | 270,087 | 0 |
| 15 | 5,441 | 1,751,544 | 5,464 |
| 16 | 19,696 | 12,481,069 | 22,406 |

Every branch gives at least 70 losses, a contradiction.
