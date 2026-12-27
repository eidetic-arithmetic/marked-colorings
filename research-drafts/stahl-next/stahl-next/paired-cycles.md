# Hiding eighteen five-sets on a cycle

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On thirteen points a cyclic order makes all of any **eighteen**
specified five-sets unstable. One may instead specify **fifteen**
five-sets and require an edge inside an additional triple. Here
unstable means containing two consecutive points.

Consequently four intersecting five-families on thirteen points
miss at least nineteen sites. They miss at least sixteen even
among the sites not containing a given triple. Apply Schrijver's
theorem on the stable sites of the cycle, which require five colors.
The [application to fourteen](#leaving-only-ordinary-demand)
below removes every case in which the large classes already
account for all marks. Run `python3 -B paired_cycles.py`.

## Cycles through a matching

Choose a free point $v$ and a perfect matching of the other
twelve points. Consider just the cycles containing all six edges.
There are $6!\,2^6/2=23040$ of them, by ordering and orienting
the blocks after $v$ and identifying reversals. Ignore sites
already containing an edge. Charge two for a remaining site of
type A, missing $v$, and one for type B, containing $v$.

The [cycle count](paired_cycles.py) gives the following numbers
of cycles on which a site is stable and minimum numbers on which
two distinct sites are both stable.

| Type | Single | With A | With B |
|---|---:|---:|---:|
| A | 6720 | 1440 | 720 |
| B | 3360 | 720 | 192 |

To fix the first site take the lower endpoint in each of the
first five or four blocks, adding $v$ in the second case. The
second site is determined up to symmetry by the number of same
and opposite choices on those blocks and the number of additional
blocks it uses. The checker tries one site for each such choice.

**Total charge at most eight suffices if at most seven sites are
of type B.** If an A is present, count the cycles making it stable
first. Each further site uses at most $3360-720$ new cycles per
unit of charge, by subtracting just the overlap with the first.
Thus at most $8\cdot3360-6\cdot720<23040$ cycles are excluded.
If only B occurs, at most $7\cdot3360-6\cdot192<23040$ are
excluded. Repeated sites can be discarded.

## Choosing the matching

For eighteen sites choose $v$ in at most six of them, using
$18\cdot5<7\cdot13$. In the second version choose $v$ outside
the triple in at most seven sites, using $15\cdot5<8\cdot10$.
Thus the condition on B always holds.

A fixed $k$-set on $n$ even points avoids containing any matching
edge with probability
$$
            R(n,k)=2^k\binom{n/2}k/\binom nk .
$$
For $k=5,4$ points of a site different from $v$, the expected
charge is $(k-3)R(12,k)=16/33$. In the second version first take
a uniformly random edge of the triple, then complete the matching
uniformly. For a site meeting the triple in $r$ points the expected
charge is at most
$$
 \frac{k-3}3\left(r(3-r)R(10,k-1)+\binom{3-r}2R(10,k)\right)
 \le\frac{16}{27}.
$$
Here an edge inside the site leaves zero charge. The bounds
$18\cdot16/33<9$ and $15\cdot16/27<9$ give the desired matching
by integrality.

## Leaving only ordinary demand

Consider a minimum-mass [first failure](five.md#theorems) at
fourteen points. Use the [seven profiles](few-units.md#result)
and count large classes at each point. A large class is maximal
of size above 550, assigned at a point of maximum degree. There
is at most one point $v$ with more assignments than its weight,
and its surplus is then one.

**Some point has fewer assignments than its weight.** Equivalently
the number $j$ of other classes is at least six without a surplus,
and at least five with a surplus.

Otherwise replace the large classes by stars at their centers,
allowing one loss per exception, and delete $v$ if present. The
$j$ other classes have to pay ordinary demand on $9+j$ points up
to those losses. Here $j=4$ with a surplus and $j=5$ otherwise.
Use [the same lower charges and row exclusions](few-units.md#counting-centers).
If there are six marks and $v$ is marked, count just one Hilton–Milner
site if any such class is centered there and none otherwise.
The other such classes have their exceptions through $v$.

As in the [triple-mark proof](retained-fourteen.md#a-cycle-for-the-remaining-classes),
keep the undominated allowances for the charge, number of
exceptions and common trace. Separate the three-leaf classes with
at least five exceptions before taking this order. Besides using
the trace or splitting into single sites, the following options
are available for three leaves.

* Four exceptions can be covered by two quadruples by the
  [two-vertex cover of the tail graph](link.md#keeping-the-number-of-exceptions-in-the-price-table).
* Five or more can be covered by one quadruple and one additional
  site by the [degree count on ten points](fourteen-centers.md#four-large-classes-on-one-matching).

Take every multiset of allowances in the remaining budget at the
double mark and elsewhere separately. Drop vanished prescriptions.
First try the [linear forest](five.md#a-general-cycle-lemma)
for any choice of splits. Then use random cycles for up to fourteen
sites on thirteen points or ten on fourteen. Finally use the two
statements above on thirteen points, taking any three points of
a common trace of size at least three for the second statement.
Here are the numbers of combinations resolved by each test.

| $j$ | Center rows | Forest | Random | Eighteen | Fifteen and triple |
|---:|---:|---:|---:|---:|---:|
| 4 | 58 | 45709 | 175 | 55 | 39 |
| 5 | 29 | 5472 | 0 | 0 | 0 |

In each case every stable site has ordinary coverage by $j$ colors.
Schrijver requires $j+1$, proving the claim.
