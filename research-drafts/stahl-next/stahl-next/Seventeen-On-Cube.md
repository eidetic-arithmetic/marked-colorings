# Seventeen misses on a minimum cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Three intersecting families of five-sets on twelve points leave
at least **75** of the 792 five-sets uncovered. This is the
ordinary problem with no point weights. The uncovered sites
can intersect or be disjoint. The [construction with 90
misses](Odd-Split.md#a-sharp-loss-on-a-single-layer) still
leaves a gap of fifteen.

We extend the [minimum matching proof](Cube-Extension.md#cube-palettes).
Use its conventions for the two parity classes, complementary
palettes and the pairs of opposite vertices. The two changes are
to enumerate through charge 17 and to count jointly the witnesses
that enforce the same exclusion.

## Extending the enumeration

If at most 74 sites are missed, the matching with the fewest
misses has at most $\lfloor 74\cdot 8/33\rfloor=17$. Keep the
[odd-vertex enumeration](Cube-Extension.md#listing-the-palettes).
When all sixteen local minima are positive, some actual cost is
one. Use that pair as origin. The other costs may include a two.
If at most one palette is empty, put the possible empty palette
on the even side as before.

Four empty palettes would already cost at least 20. From two or
three empties the replacement by a singleton decreases the cost
by at least two at each step. The single-empty enumeration finds
none below 15, so only two empties at cost 17 are possible. Test
every way to restore a second empty palette to a single-empty
assignment of cost 15, including both choices of parity and
orientation. The charge-17 pass found no such restoration.

## Multiple witnesses

Use the [same disjoint pieces](Cube-Extension.md#packing-forced-losses-among-the-600-other-sites).
Write $c$ for the known misses on the first cube, $h=17-c$,
and $R$ for the further missed witnesses. For an outside site
$u$ and a forbidden color, let $d$ count current witnesses of
that color disjoint from $u$. Each such witness on its own
forbids the color. Restoring the color requires omitting all
$d$ witnesses. An outside site has at most four disjoint cube
sites, since it must have exactly one complete pair to have
any, and then the two unused pairs supply just four choices.

For a union $U$ of packed pieces let $q_e(U)$ charge a witness
$e$ the sum of $12/d$ over its disjoint sites in $U$, for its
own color and only when $d\le h$. This is integral. The omitted
witnesses together pay at least 12 per failed piece, since at
least one of its original exclusions failed and the pieces are
disjoint. The penalty replacing $12(d_e(U)-1)$ in the first
matching bound is therefore $q_e(U)-12$.

With a [second matching](Cube-Extension.md#any-second-matching)
$N$, keep only pieces outside its cube and use
$$
       w_e=q_e(U)-12(1+[e\text{ outside the cube of }N]).
$$
For $v=c+b+\#\text{retained pieces}$ as there, a counterexample
needs $\sum_{e\in R} w_e\ge12(v-74)$. Use the largest $h$
positive weights, padding by zero. If $v\ge75$ some further
omitted witness must satisfy $h w_e\ge12(v-74)$. With $h=1$
intersect these candidate sets. Otherwise use the shortest set
found. Recompute the witnesses on each branch.

A branch with no possible further witness must be excluded by
a lower bound or by the empty intersection of candidate sets.
The checker asserts that every other branch has a nonempty,
proper set of candidates and positive remaining allowance. Each
child decreases that allowance. This certifies a lower bound
of 75 without presuming that all singly colored edges are used.

## Replay

Run [the checker](cube_extension.cpp) from this folder with GNU
C++17 and assertions enabled.

~~~sh
g++ -O3 -march=native -std=c++17 -Wall -Wextra cube_extension.cpp -o /tmp/proof75
leancap-run /tmp/proof75
~~~

The odd column uses the sum of the local minima with the
origin charged one in the positive-minima search. This search
may also cover a labeling having a zero minimum at the origin.
Overlaps in the list are harmless.
The next two columns count complete assignments by actual charge
and the subset having an empty palette. The two test columns
include recursive calls, with the current total of known misses
in place of the original charge. They count visits to the
[re-pairing test](Cube-Extension.md#re-pairing-two-coordinates) and
the subsequent packing and alternate matching test.

| Charge | Odd | Complete | With empty | Re-pairing | Alternate |
|---:|---:|---:|---:|---:|---:|
| 10 | 19 | 267 | 0 | 267 | 267 |
| 11 | 19 | 794 | 0 | 2,130 | 2,130 |
| 12 | 127 | 7,826 | 0 | 12,608 | 12,585 |
| 13 | 371 | 39,123 | 0 | 43,224 | 42,383 |
| 14 | 1,505 | 270,087 | 0 | 275,137 | 246,336 |
| 15 | 5,441 | 1,751,544 | 5,464 | 1,662,036 | 831,454 |
| 16 | 19,696 | 12,481,069 | 22,406 | 10,798,281 | 1,414,934 |
| 17 | 43,999 | 70,463,786 | 191,882 | 49,490,285 | 791,835 |

No second empty palette survives. At depths zero through seven
the respective numbers of checks are
$$
85\,014\,496,\quad 16\,167,\quad 9\,540,\quad 4\,720,\quad
1\,057,\quad 0,\quad 0,\quad 0.
$$
The combined replay of `c12bbc8fa`, with progress reporting
after each choice of the singleton multiplicities, passed every
assertion. Thus a total of at most 74 misses is impossible.
