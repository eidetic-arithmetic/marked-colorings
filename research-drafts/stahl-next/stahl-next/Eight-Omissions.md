# A tight matching with at most eight losses per omission

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The conclusion

Let $D$ be a multiset of 52 five-sets on twelve points. Assume
each perfect matching retains at least twelve occurrences, meaning
that they contain no edge of the matching. Among matchings
retaining exactly twelve, minimize the largest number $k$
omitting any one edge. Then
$$
                                k\le8.
$$
If $k=8$, every minimizing matching has at most three different
omissions, and its [signed counts](Simultaneous-Pairings.md#the-signed-counts)
satisfy $P=3W+S=36$. The eight sites with the most common
omission are distinct even modulo simultaneous reversal on
their five coordinates.

This is a restriction on all optimal covers, including possible
[marked deficits](Eleven-Deficits.md#the-bounds). It uses two
rounds of switching. The first restricts the possible omissions
on **every** minimizing matching. In the remaining case at ten,
the second forces a tight matching violating that restriction.

## Switching at a most frequent omission

Use [the extra charge](Mixed-Omissions.md#when-a-switch-must-cost-extra).
There are tight matchings by averaging, and the
[single omission argument](Mixed-Omissions.md#ruling-out-a-single-omission-everywhere)
already gives $k\le11$. Assume $k\ge8$, fix any minimizer and
write $i$ for its most frequent omission. Call the $k$
occurrences omitting $i$ the main list and the other $12-k$
occurrences the extras.

Switch $i$ with $j$. Every occurrence omitting one of $i,j$
survives and omits one of the two new edges. They are the only
ones with these omissions. Indeed any entering occurrence
contains a full old edge on these four points, so it now meets
both new edges. The number of occurrences available for all
unchanged omissions together, if the switch gives a tight
matching, is at most $12-k<k$.

Let $d$ count coordinates $j$ for which **some** switch removing
a largest sign-product class on $i,j$ gives fewer than $k$
occurrences for *each* of the two new omissions. Such a switch
cannot give a tight matching, by the definition of $k$. Hence
$$
                              P+6d\le60.                         \tag{1}
$$
At equality all the minimizing simultaneous switch choices
of [the same argument](Mixed-Omissions.md#when-a-switch-must-cost-extra)
give tight matchings.

## Removing repetitions on the main list

Project onto the sixteen sign classes on the other five
coordinates modulo simultaneous reversal. Every main occurrence
gives a unit mass. For each extra omitting $j$, forget its sign
at $i$ and fill $j$ both ways with mass $1/2$ each. Write $a_x$
for these projected masses. Their sum is twelve. The ten
two-sign sums are exactly $w_{uv}$ off $i$. The five four-sign
sums are $q_{iu}$ since a filled sign averages to zero in any
product containing it.

Let $s_\chi$ be these fifteen sums and put $V=\sum_{j\ne i}|w_{ij}|$.
Every partition with block $i,u$ has $\sigma_G\ge|q_{iu}|$.
Consequently
$$
   20\ge P/3\ge V+\sum_{\chi\ne1}|s_\chi|
             \ge V+|16a_x-12|                                  \tag{2}
$$
for every class, by Fourier inversion. If two main occurrences
use the same class, equality is forced, $V=d=0$, and every
class has mass at most two.

In this case each $w_{ij}=0$ is a sum of $12-k-r_j$ signs,
where $r_j$ extras omit $j$. Thus all five $r_j$ have the parity
of $12-k$. They cannot all be odd since their sum is at most
four. At most two are positive. Every $j$ with $r_j=0$ must
be constant on the main list, since otherwise either switch
would split its $k$ occurrences and contribute to $d$.
There are therefore at most four classes used by the main
list. This forces $k=8$, two varying coordinates, and two
occurrences of each of the four words with the other three
coordinates fixed. Each varying coordinate has $r_j=2$ and
splits the main list four against four. Neither new omission
can reach eight, contradicting $d=0$.

## The finite list and the second switch

The [checker](eight_omissions.cpp) numbers coordinates from zero,
takes $i=5$ and uses zero for the bit of an omitted coordinate.
Normalize one extra by permuting the other five coordinates and
flipping ends, so it omits zero and chooses all zero bits.
List the remaining extras in nondecreasing order with repetition
from the 160 sites not omitting 5. Keep the least list under the
48 operations permuting $1,\ldots,4$ and possibly flipping
coordinate zero. Each operation fixes the normalized extra.

Choose $k$ different main classes out of sixteen, initially with
bit four zero. The value $P$ is independent of the choice of
representative because all the products have even degree.
For $P\le60$ check all $2^k$ ways of choosing the representatives.
For a switch dropping the class of bit sum $r$ modulo two,
end one of $j$ is now paired with end $1-r$ of $i$. Count
the main occurrences choosing that end of $j$ and add the
extras omitting $j$ and choosing that end of $i$. This is one
of the two new omission counts, with the other obtained by
subtraction from $k+r_j$. Use this rule in (1), trying both
switches at a tie.

| $k$ | Extra lists | Class choices over all lists | Passing $P\le60$ | Oriented lists tested | Passing (1) |
|---:|---:|---:|---:|---:|---:|
| 11 | 1 | 4,368 | 0 | 0 | 0 |
| 10 | 18 | 144,144 | 2,614 | 2,676,736 | 3,080 |
| 9 | 507 | 5,800,080 | 0 | 0 | 0 |
| 8 | 17,958 | 231,119,460 | 32,556 | 8,334,336 | 43,184 |

At eight the checker verifies the asserted conclusions and
$2\le d\le4$. At ten, **all** 3,080 lists have $P=36$, $d=4$,
and both extras omit the same edge. Thus if the minimum were
ten, every tight matching would have at most two omissions.
Indeed those with largest count ten have just passed this test
and larger counts leave at most one extra.

But equality holds in (1) at ten. For each partition of the
coordinates into three blocks, form the eight choices of
surviving bit sums on the blocks. In each block with two
selected ends their bit sum must equal the chosen bit. In the
remaining block, record the new edge missed by the survivor.
If the selected end is on the lower coordinate and has bit
$x$, the missed edge has lower bit $1-x$. For an end on the
higher coordinate with bit $y$ and chosen surviving bit $t$,
the missed edge has lower bit $y+t$ modulo two.

Among the four pairs of opposite choices take those minimizing
the sum of their two survivor counts. For **each** of the
3,080 lists the checker finds a partition and a choice in
such a minimizing pair with at least three omissions already
among the survivors. The switched matching is tight. Adding
the entering occurrences preserves the three different
omissions, a contradiction.

## Replay

Run with assertions enabled.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra eight_omissions.cpp -o /tmp/eight-omissions
leancap-run /tmp/eight-omissions
~~~
