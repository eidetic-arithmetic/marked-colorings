# At most five flags per direction below thirty-two marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube, a solution with at most 31 marks has **at most five
flags in every direction**. The proof uses the
[five-cube price bound](Flag-Price.md#the-five-dimensional-price)
and its [equality restrictions](Flag-Equality.md#theorem).
Four small six-dimensional cases use the existing ordered RUP checker.

Fix a direction $j$ with flag set $R_j$ in the folded five-cube.
Write $t=|R_j|$. For each transverse axis $i$, write $d_i$ for
the number of its edges in $\partial R_j$. Every such edge needs
an original $i$-mark in its group of four, and these groups are
disjoint. Hence $s_i\ge d_i$. Moreover $s_i-t_i\ge d_i$, since
an original flag sits in just one group and pays one unit of price.

The [spectral bound](Flag-Price.md#applying-the-prices-in-all-six-directions)
gives $2t+|\partial R_j|\ge 6t-t^2/4$. This is at least 32 for
$8\le t\le16$.

## Directions with exactly the boundary count

Suppose $s_i=d_i$. Then $i$ has no flag, every one of its marked
edges lies in a boundary group of $R_j$, and the vertical bits
can be set to zero when projecting along $i$. Call these directions
exact. In the $j$ groups there are $d_i$ groups containing a single
original $j$-flag and
$$
                         a_i=(t-d_i)/2
$$
groups containing two. A group containing two flags is not a
boundary group. It therefore has no $i$-mark on either associated
square. In the [repair table](Curl-Projection.md#the-repair-table-in-every-dimension)
this gives $A=B'=0$, so each slab keeps one projected $j$-flag.
The two flags decrease combined price by two relative to the
original horizontal marks. A group containing no original $j$-flag
cannot create one, since it also has no $i$-mark. Thus each slab
has at most $t-a_i$ flags along $j$, and the combined price is at
most
$$
                         m-d_i-2a_i=m-t .
$$
No positive charge is possible in any direction here, since the
vertical bits are zero. A group with both new flags would require
both square bits to be one, hence at least two original marks.

## Seven flags

If $t=7$, the boundary is odd and the spectral bound is greater
than 15, giving $|\partial R_j|\ge17$. Since $s_j\ge14$ and
$m\le31$, the size is exactly 17 and every transverse direction
is exact. Choose one with $d_i\le5$, which exists because the
five counts sum to 17. Its two slabs have at most $7-a_i\le6$
flags along $j$. Along every other axis the original flags
vanish, and the new counts are at most $\lfloor s_i/2\rfloor$
by the [group bound](Flag-Price.md#the-price-of-removing-one-direction).
Thus both slabs qualify for the 12-unit price bound. Their
combined price is at most $31-7=24$, so their flags are even
in each direction. The [groupwise parity identity](Flag-Equality.md#transferring-parity-back-to-six-dimensions)
would make the original count $t$ even.

## Six flags

If $t=6$, the boundary is even and the spectral bound gives
$|\partial R_j|\ge16$. The outside slack is
$$
                \beta=m-s_j-|\partial R_j|\le3.
$$
Every transverse flag consumes at least one unit of slack,
because $s_i-t_i\ge d_i$. For any exact axis $i$, both projections
are light. Along $j$ they have at most six flags as above and
along any other axis there are at most
$t_k+\lfloor s_i/2\rfloor\le\beta+3\le6$ flags. The combined
price is at most $m-6\le25$, so at least one slab has price
exactly twelve.

If an exact axis has $d_i=0$ or $d_i=4$, its price-twelve
slab contains the $a_i>0$ retained $j$-flags from the doubled
groups. In each single original flag group, both slabs have an
original mark in direction $j$, and exactly one has a projected
flag. The price-twelve slab cannot keep an unflagged mark on
its flagged axis $j$. Consequently all $d_i$ flags from these
single groups must be in that slab. This gives the odd count
$a_i+d_i=(6+d_i)/2$, contrary to equality. Thus
$$
                   s_i\ge d_i+[d_i\in\{0,4\}].
$$
Also $s_i\ge2$ by the [singleton bound](Checkerboard-Slabs.md#the-bound).

The [case generator](six_flag_cap.py) takes axis zero to have
a largest flag set, as justified by the
[finite reduction](Matching-Squares.md#finite-reduction). All its
seven size-six shapes use at most 31 marks in the boundary test.
The new directional counts eliminate three shapes. For the four
others the original six-cube tests with these direction counts
give independently checked empty-clause derivations.

| Shape | RUP inferences with CaDiCaL 2.1.2 |
|---|---:|
| $(0,1,2,3,4,5)$ | 37972 |
| $(0,1,2,3,4,7)$ | 13798 |
| $(0,1,2,3,4,11)$ | 52001 |
| $(0,1,2,5,6,7)$ | 34838 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B six_flag_cap.py --checker /tmp/square_rup
~~~
