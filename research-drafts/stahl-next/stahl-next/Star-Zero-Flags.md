# Thirty-four marks at a full star without flags

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
in dimension six, suppose the opposite flags all vanish.
If a vertex has all its incident edges marked and its antipode
has at least one incident mark, then **there are at least 34
marks**. This settles the [weighted star questions](Separated-Stars.md#sufficient-cube-tests)
for one star with no flags, and the fourth and fifth
questions there for two nonadjacent stars with no flags.

## Saturation of the projection

The [zero-flag theorem](Zero-Flags-Tight.md#result)
leaves $m=32,33$, where $m$ counts marks. Translate the
specified star to the origin and sort the directional mark
sizes $s_v$ in decreasing order. Each is at least two by
the [singleton bound](Checkerboard-Slabs.md#the-bound).
Project along any axis $v$ with zero vertical bits.
The projected flags in a transverse direction $i$ are
exactly the nonzero ordinary square sums $c_{iv}$ on
opposite pairs of squares, in both slabs. Each flag
requires two original marks on each of $v,i$, one per
square, and distinct flag groups on $i$ use disjoint
marks on each axis. Thus if $k_i$ is the projected
flag count along $i$,
$$
       2k_i\le\min(s_i,s_v),\qquad k_i\le6 .
$$
Indeed $k_i\ge7$ would require $14+14+4\cdot2>33$
original marks. If $K=\sum_{i\ne v}k_i$, the combined
repaired mark count is at most $m-s_v+2K$, since
each new flag group needs at most two added marks.
It is at least $18+16=34$ by the
[full-star slab bound](Full-Star-Slabs.md#result)
and [ordinary minimum](Matching-Squares.md#sharp-through-dimension-five).

The combined price is at most $m-s_v$. It is at least
26. Indeed the star slab pays at least thirteen, and
if the other pays twelve then both have even flag counts
by [price equality](Flag-Equality.md#theorem), so the
star slab pays at least fourteen. This gives
$s_v\le m-26$. At equality every nonzero $i,v$ square
has **exactly one** original $i$-mark. Otherwise the two
opposite squares of that group would already have at
least three $i$-marks and fewer than two repairs, lowering
the combined price below 26. Also, if any $k_i$ is odd
at equality, both prices are thirteen. The star slab
needs eighteen marks, so $K\ge5$.

## The finite check

Use the [local curl equations](Local-Curl.md#local-equations)
with flags zero. A single variable encodes the two opposite
squares of a pair. Use the support requirement on each
individual square, the three-face identity, and a nonzero
row clause for every corner with last bit zero and every
axis order starting with zero whose second entry is less
than its last. Impose exact odd parity on the natural order.

At $m=32$ every original mark must be the unique mark of
its direction on some nonzero square, since otherwise it
could be removed, contradicting the zero-flag theorem.
At $m=33$ impose this only away from the star and the
opposite star, using the preceding exclusion at 32.
For each such mark on axis $i$ the
[generator](star_zero_flags.py) introduces witness bits
for the possible transverse directions $j$, requiring
a nonzero $i,j$ square and the other $i$-edge unmarked.
It also requires that either the physical opposite mark
is present, or a parallel translate of that opposite mark
by some $j$ is present, by the opposite square.

The exact directional counts, star and opposite witness,
and projection constraints above complete the test. With
CaDiCaL 2.1.2 the [ordered RUP checker](square_rup.cpp)
derived the empty clause in every profile.

| Marks | Profiles | Checked inferences |
|---:|---:|---:|
| 32 | 5 | 171691 |
| 33 | 19 | 569764 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B star_zero_flags.py --checker /tmp/square_rup
~~~
