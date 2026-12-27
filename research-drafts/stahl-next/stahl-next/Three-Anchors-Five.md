# Seven units on three points by counting the five-set cores

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For $k\ge4$, $n\ge2k$, demand $1+e(S)$ with $W\le7$ units on
at most three points costs exactly $n-2k+2+W$ names.

At $k\ge6$, $n\ge2k+2$, a saving with arbitrary weights on
three points would have the following consequence. Choose one
name on each ordinary site. In every ordering of the ordinary
points some disjoint interlacing sets $A,B$ of sizes $k-5,k-6$
have at least $n-2k+9$ different names on sites avoiding $A$
or avoiding $B$.

## A five-set lemma without properness

Let $d\ge9$. Label all five-sets of $d$ points with exactly
$d+1$ names. Suppose **each name has a transversal of size
at most five**, meaning a set meeting every site of that name.
Then deleting some pair of points leaves at least $d-6$ names.

Suppose instead all pair deletions leave at most $d-7$ names.
Call the intersection of the sites of a name its core, and
let $t_x$ count the cores containing $x$. On deleting $x$
each remaining point has to occur in at least $8-t_x$ cores
of the remaining classes. Consequently
$$
         (8-t_x)(d-1)\le5(d+1-t_x),\qquad
         t_x\ge3+\frac{5}{d-6}.
$$
Thus every $t_x\ge4$, and $t_x\ge5$ for $d=9,10$.

Write $u,h$ for the numbers of empty cores without and with
a two-point transversal, respectively. Write $s,t,q,w,z$ for
the numbers of cores of sizes one through five. Put
$$
 E=5(u+h)+4s+3t+2q+w,\qquad H=25h+16s+9t+4q+w.
$$
The total core size is $5(d+1)-E$, so $E\le d+5$, and
$E\le5$ for $d=9,10$.

A pair is an extra transversal for a class when it hits all
sites yet misses its core. There are at most $H$ such
incidences. Indeed remove the core of size $5-e$ from all
sites of the class. Every transversal pair hits a fixed residual
$e$-set, and for each of its $e$ points the second point
has at most $e$ choices by a residual set missing the first
point. Summing all transversal pairs, each lost name counted
once per pair, gives
$$
 (d-1)(d+5-E)+H\ge 10z+6w+3q+t.                               \tag{1}
$$
Here each pair loses at least eight names and the right side
corrects for counting twice when both points lie in a core.

Let $L$ be the points with $t_x=4$, so $|L|\ge E-5$. For each
core write $i$ for its number of points of $L$. A pair of
points of $L$ must have at least one extra transversal incidence
per common core, since their two counts sum to only eight. Hence
$$
 H\ge\sum\binom i2 \ge 12|L|-6(d+1),                          \tag{2}
$$
using $\binom i2\ge3i-6$. For a sharper check, sum
$\binom i2=\sum_{j=1}^5(i-j)_+$ over the cores. The sum of
$(i-j)_+$ is at least the positive part of $4(E-5)$ minus
the sum of the core sizes truncated at $j$.

We also delete at most $5u+2h$ points to suppress the
empty-core classes, then one point per core of size less
than $j$ in the other classes. On any $m$ points still
available each surviving core of size $i\ge j$ can cover at
most $\binom{m-i}{5-i}$ sites. Thus for $1\le j\le5$, writing
$c_1,\ldots,c_5=s,t,q,w,z$, we need
$$
 \binom m5\le\sum_{i=j}^5 c_i\binom{m-i}{5-i},\qquad
 m=d-5u-2h-\sum_{i<j}c_i.                                      \tag{3}
$$
Pad the deletion if needed. Binomials with top less than
bottom are zero.

## Bounding the size and checking the profiles

Let $R$ be largest with $\binom R5\le d+1$. Equation (3) at
$j=5$ gives
$$
 d-E+3h+3s+2t+q\le R,\qquad
 H\le E+7(3h+3s+2t+q)\le E+7(R+E-d).
$$
Combine with (2) to get $4E\le66+7R-d$, and use $E\ge d-R$
to obtain $5d\le66+11R$. For $d\ge30$ we have $R\le d/4$,
since $R\le7$ suffices and $\binom R5>4R+1$ for $R\ge8$.
This would give $9d/4\le66$, impossible.

The [short checker](three_anchors_five.py) enumerates all
profiles for $9\le d\le29$ with the bounds on $E$, then
applies (1), the sharper form of (2), and (3).
Run `python3 -B three_anchors_five.py`. Only
$$
 (d;u,h,s,t,q,w,z)=(11;1,0,0,0,0,0,11),\quad
                    (13;1,1,0,0,0,0,12)
$$
remain. Delete the indicated five-point and, if present,
two-point transversals. On six surviving points all six
five-sets have different names with cores of size five.
Every pair there lies in four common cores. Since at most
$h$ extra incidences can help each pair, $t_x+t_y\ge12-h$
for all fifteen pairs on these points. This requires total
core size at least $3(12-h)+4(d-6)$, exceeding $5z$ in both
cases. This proves the lemma.

## Applying the lemma to the signed chains

Use the [anchor construction](Three-Columns-Anchors.md#a-criterion-with-varying-ranks),
with $p=n-2k-1$. At a deep face with $a=b=4$ the two
anchored lists come from two labelings of the five-sets on
$d=p+8$ free points. If they agree and have size $d+1$, each
name in the first has a five-point transversal given by
any witness in the second. Indeed positive and negative
witnesses have disjoint fixed anchors, so they have to meet
among the free points. But any pair deletion in the first
leaves at most $p+1=d-7$ names, by extending the opposite
anchor with that pair and all three marks. The lemma rules
this out.

For $k\ge6$ keep all faces with $a,b\le5$, $a+b\le9$.
The proof through (4) of the
[anchor construction](Three-Columns-Anchors.md#inserting-the-current-face)
applies at $a+b<9$. At a deep face, either one deficit
is three, covered by the single deletion count, or both
are four, just proved. The final alternating faces have
$a+b=9$, with deficits four and five in either order.
Exactly the [last parity step](Three-Columns-Anchors.md#alternating-parity)
now proves the local assertion. With $W\le7$ only $p+9$
names would be available at a saving, a contradiction.

At $k=5$ the two lists on the empty pair coincide with the
entire ordinary palette. At a saving with $W\le7$ its size
is at most $p+9$. The lemma rules out equality and the
[preceding theorem](Three-Columns-Anchors.md#theorem)
rules out all smaller sizes. Rank four was already covered
for arbitrary weights by the single deletion bound there.
The smallest orders and the upper bound are unchanged.
