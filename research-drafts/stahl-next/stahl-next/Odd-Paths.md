# Monochromatic paths across odd blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The question and five exchanges

Partition a finite ground set into blocks of sizes $2k_i+1$.
A vertex takes $k_i$ points in each block. Color these vertices
arbitrarily with two colors. Is there a **monochromatic** path
of $k=\sum_i k_i$ exchanges, each within one block, using each
point at most once? Such a path uses all but one point of every
block. Independently rounding up in any blocks gives the same
problem by complementing the choices in those blocks.

**The answer is yes for $k\le5$, for arbitrary colors.** In
every dimension it is yes for a single quadratic on this
product, by the [odd-block lemma](Plane-Components.md#removing-all-forced-changes-on-one-row).
On one block it asks for a monochromatic tight path of $k+1$
consecutive windows on $2k$ of $2k+1$ points. Even this case,
if true for all $k$, would imply the
[one-change assertion](Two-Spare-Paths.md#a-tight-path-version)
in all dimensions and hence the [marked price](Cut-Paths.md#an-integer-inequality-on-every-path)
for the two-spare orders. In the one-block case the number of
points cannot be reduced since membership of one specified point
separates the two ends on $2k$ points.

## Two alternatives at the first failure

Suppose $k$ is the first failure for any product. In a block
with $k_i\ge2$ take any three points $D=\{i,j,l\}$. Replace
them by one new point $*$ and reduce the quota by one. The
following alternative holds **for each choice of $i$**.

1. There are a point $y$ in the same block outside $D$ and a
   fixed set $B$ off $D+y$ such that, among the six extensions
   of $B$ by two of those four points, exactly
   $B+\{j,l\}$ and $B+\{i,y\}$ have one color and the four
   others have the opposite color.
2. Outside $D$ there is a path $T_0,\ldots,T_{k-1}$ of
   disjoint exchanges, using every point outside $D$ in the
   specified block. All $T_s+i$ have one color $c$. Both
   $T_s+j$ and $T_s+l$ have the other color at both ends.
   For $z=j,l$, let $A_z=\{s:h(T_s+z)=c\}$. Both sets
   are nonempty and
   $$
         \min A_j\le1+\max A_l,\qquad
         \min A_l\le1+\max A_j .
   $$

To see this, lift a set in the smaller product containing $*$
by replacing $*$ with $j,l$, and one omitting $*$ by adding $i$.
Color by the lifted set. Apply minimality to obtain a
monochromatic path in the smaller product. If $*$ moves, orient
the path so it leaves in exchange for $y$. The lifted step can
be made in two exchanges through any one of the four other
extensions. Every such intermediate must have the opposite
color, giving 1. If $*$ does not move it must be the unique
unused point in its block. Both ends allow the extra exchange
of $i$ for either $j$ or $l$, forcing the other color there.
If $A_j$ is empty, use the entire path with $j$ present and
finish by exchanging $j$ for $l$. And if $\max A_l+1<\min A_j$,
use $j$ until the position $\max A_l+1$, exchange it there for
$l$, and finish with $l$. Both produce a forbidden path, as do
the reversed alternatives. The proof of 2 alone also applies
to a block of size three by fixing $i$ and omitting that block.

## Why the order must be free

Even for four triples, with one chosen point from each, the
order of the four blocks cannot be prescribed. In lexicographic
order on $\{0,1,2\}^4$ use the following colors.

~~~
111010001111100010101001100101011010010111100100100011010001111101010110001100001
~~~

Here is the direct check for the order $0,1,2,3$.

~~~python
from itertools import product
colors = "111010001111100010101001100101011010010111100100100011010001111101010110001100001"
h = dict(zip(product(range(3), repeat=4), colors, strict=True))
ends = set(h)
for i in range(4):
    ends = {y for x in ends for a in range(3) if x[i] != a
            for y in [x[:i] + (a,) + x[i+1:]] if h[x] == h[y]}
assert not ends
~~~

## Verification of the five-exchange theorem

Use induction on $k$. The empty path works at zero. Discard
singleton blocks, and sort the positive quotas in decreasing
order. In the last block prescribe one point present and another
absent. The smaller product has a monochromatic path of length
$k-1$. Permute points within each block so the departing points
and the arriving points on this path are in standard order
within that block. We may sort the moving blocks of size three
in their order of use by permuting equal blocks. Swap colors
to make the path positive.

The [generator](odd_paths.py) requires such a path using a
variable at each possible tuple of numbers of moves made in
the blocks. The terminal tuple is required. A required tuple
forces its color positive and, unless initial, requires one
of its immediate predecessors. Tuples violating the sorting
of the moving triples are forbidden. Thus the normalization
allows all interleavings needed by the induction.

For every vertex $Y$ use a reachability variable for each mask
of used points. In each block record equally many points in
and out of $Y$ until just one point remains unused. At that
time mark the entire block unavailable. This loses no legal
exchange in that block. Require the empty mask at every vertex.
For each legal exchange, reachability and agreement of the
two colors force reachability at the new vertex with the updated
mask. Forbid the full mask at every vertex. An actual failure
would satisfy all these implications by using actual reachability.

Run with CaDiCaL 2.1.2 and the independent [ordered RUP checker](square_rup.cpp).

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B odd_paths.py --checker /tmp/square_rup
~~~

All 18 formulas are unsatisfiable with 604,046 RUP inferences.
The last seven counts are as follows.

| Quotas | Variables | Clauses | Inferences |
|---|---:|---:|---:|
| 5 | 211,601 | 3,493,654 | 229,716 |
| 4,1 | 92,615 | 1,243,630 | 105,088 |
| 3,2 | 89,958 | 1,075,916 | 60,836 |
| 3,1,1 | 40,643 | 464,326 | 46,240 |
| 2,2,1 | 38,709 | 423,018 | 33,851 |
| 2,1,1,1 | 17,562 | 182,007 | 61,788 |
| 1,1,1,1,1 | 8,035 | 78,289 | 15,277 |
