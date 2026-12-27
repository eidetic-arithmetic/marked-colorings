# Thirty-two marks with exactly one flag

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [six-cube matching tests](Matching-Squares.md#an-exact-projection),
a solution with exactly one opposite flag has **at least
32 marks**. Three cases at the flagged pair suffice for the
independent RUP replay.

## Directional bounds

Suppose $m\le31$, and let $j$ be the flagged direction.
Use [internally aligned price projections](Light-Slabs.md#result)
with the boundary charges minimized. If projecting along
$i$ yields a direction with seven projected flags, then
$s_i\ge14-t_k\ge13$ for that transverse direction $k$.
There cannot be an eight-flag direction by the same
[mark count](Light-Slabs.md#counting-the-original-marks-of-a-heavy-direction).
Each slab therefore pays at least eleven: a light slab
pays twelve, and seven flags have boundary four in the
folded four-cube. But the combined price is at most
$m-s_i+2t_i\le31-13+2=20$, a contradiction. The optimized
projections are light in all directions.

In direction $j$ the two prices give $24\le31-s_j+2$,
so $s_j\le9$. In each other direction $i$ an original
odd transverse flag count forbids two price-twelve slabs
by [the parity transfer](Flag-Equality.md#transferring-parity-back-to-six-dimensions).
Here $t_i=0$, so $25\le31-s_i$ and $s_i\le6$.
The replay uses fixed vertical orientations. These
projections are also light by the
[group count](Flag-Price.md#the-price-of-removing-one-direction).
When projecting $j$ there are no original transverse flags
and at most four new ones per axis. When projecting another
axis there is at most one original transverse flag and at
most three new ones per axis.

## Three normal forms and replay

Put the only flag in direction zero at the origin.
The identity $c+Bc=dr$ makes the curl invariant except on
the five pairs of opposite squares through the flagged
edge and its opposite. In these five groups exactly one
square has nonzero curl. Opposition exchanges the sides,
so the minority side has either zero, one, or two nonzero
squares. Permute the five transverse axes to put these
squares first.

Take a solution with fewest marks among such counterexamples.
Every unflagged mark must uniquely serve some square in its
direction. At each physical edge of the flagged pair at
least one incident square has both transverse edges
unmarked. Otherwise that flag can be erased by flipping
the bit of this physical edge with the same mark budget,
contrary to [the zero-flag minimum](Zero-Flags-Tight.md#result).

The [case generator](single_flag_curl.py) imposes these
minimality conditions, the
[local curl equations](Local-Curl.md#local-equations),
the [curl graph conditions](Curl-Cut.md#result), and the
[fixed price tests](Local-Curl.md#four-flags-when-every-direction-has-three-marks).
It tests both endpoint choices in the sole flagged
direction. The independent checker verified these
derivations with CaDiCaL 2.1.2.

| Nonzero squares on the minority side | Checked RUP inferences |
|---:|---:|
| 0 | 120685 |
| 1 | 673110 |
| 2 | 660840 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B single_flag_curl.py --checker /tmp/square_rup
~~~
