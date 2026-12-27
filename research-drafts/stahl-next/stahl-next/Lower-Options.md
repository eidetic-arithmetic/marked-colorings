# A five-extension choice or two four-extension choices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on sixteen points take maximal
classes. At each deficient four-set $X$ there is a class with
**exactly five extensions**, or **two distinct classes with
exactly four extensions each**. In the absence of a five-extension
choice the complete list of cores of size at least two on the
opposite twelve points has sizes
$$
                         244,\qquad 344,\qquad 444.
$$
Here the digits list the sizes, including multiplicities. Each
profile requires [at least two empty cores](Lower-Surplus.md#theorem).
The [trimmed rows](Lower-Active.md#theorem) further exclude $244$
and two empty cores in the other lists.

The assertion about cores holds for any $7+W$ intersecting
families supplying $1+e(S)$ if the weights on $X$ are bounded
by a permutation of $(2,1,1,1)$. The [weight restriction](Lower-Cores.md#two-deleted-marks)
gives this condition in the first failure. With maximality the
core size is exactly the extension count.

## Four or more larger cores

Use $Y,M,m,z,q_y,a_y$ from the [single empty core argument](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing).
Suppose no core has size five. Some core has size four by
[the deficient-set theorem](Lower-Deficient.md#theorem).
We first exclude $m\ge4$, with no hypothesis on the weights.

Here are two ways to use cores that do not fit in a site.

* If two points outside all the cores can be omitted, the other
  ten cannot split into five-sets cutting at least four of the
  cores. Indeed for the two sites together the singleton and
  empty-core families plus all the other cores can give at most
  $7+e(Y)-4$ colors minus the singleton counts at the omitted
  points. Each omitted point has at least one singleton beyond
  its weight. This is one short of the two demands.
* If $v$ can be omitted and the remaining cores made unstable
  on an eleven-cycle, then $a_v\ge m-3$. Take every other point
  for five steps, starting at each of the eleven points. Each
  consecutive pair of sites is disjoint and every point occurs
  five times. Only singleton and empty-core families help. Thus
  $5(m+5+z-a_v)-44\le5z$ by the same count as in
  [the split argument](Lower-Split.md#consequences-for-the-support).

Let $p$ be the number of pair cores. By the [four-list
bound](Lower-Four-Lists.md#theorem) there are one or two other
cores.

### A four-set and pairs

The pair graph has matching number at most two. It needs at least
three vertices to cover it by the [cover bound of six](Lower-Deficient.md#a-covering-condition-on-the-cores).
It has at most five edges, counting multiplicity, since
$210p+322\le1518$ by the same size count used for
[pairs and triples](Lower-Deficient.md#pair-and-triple-cores).

By König's theorem it contains an odd cycle. For a five-cycle
the union of all cores has size at most nine. Omit two points
outside it and split four edges of the cycle by alternating along
the path. Otherwise there is a triangle. There must be an edge
disjoint from the triangle. If all edges met it, each of its three
vertices would need an outside neighbor to prevent the other two
from covering the graph, requiring at least six edges. Any further
edge must touch these five vertices since the matching number is
at most two. Thus the union with the four-set has size at most
ten. Omit two points outside. Split two triangle edges and the
separate edge. They use three places on one side and two on the
other. The four-set can also be split since neither side has yet
received four points. Fill to size five, contradicting the first
test in both cases.

### Two larger cores and pairs

Now the pairs meet each other, so form a star or a triangle,
allowing repetitions. In the triangle case their union with the
two other cores has size at most eleven. In the star case choose
two of the pairs. If their union with the two other cores has at
most ten points, we can again split those four cores after omitting
two points outside that union. Here is the detailed count for
this slightly stronger use of the first test.

Indeed, color the two pairs across the sides, using at most two
places on either side. If needed split the next core, of size at
least three. If all its assigned points are on one side, put a
fresh one on the opposite side. If none are assigned use one on
each side. The four-set can now also be split, since neither side
has more than three assigned points. Fill both sides to five.
Any further star edge uses the center, so contains at most one
omitted point. Each further core meeting an omitted point is
also lost on both sites. These losses compensate exactly for
the possible reduction of the singleton counts at the omitted
points, as $a_y\le q_y$.

It remains in the star case that every two selected edges and both
larger cores together cover eleven points. This forces distinct
star edges and two disjoint four-sets separate from the entire
star. With three or more leaves, match the center to one leaf,
two further leaves to each other and a pair internally in each
four-set. Complete to a perfect matching on $Y$. The two four-set
classes and the class on the first edge do not help. The classes
on the other two star edges have disjoint supports on this matching
and can be replaced by one star at the center. This saves four
colors, contradicting [ten losses](ten-losses.md#theorem).
For exactly two leaves the union has eleven points. Omit the
twelfth, and take a cycle using the two star edges and an edge
of each four-set. This contradicts the second test since $a_v\le0$.

For a triangle omit two points outside the total union if it has
size at most ten. The same splitting of two incident edges and
both larger cores works. If the union has eleven points, the two
other cores must be disjoint four-sets separate from the triangle.
Match one triangle edge and a pair in each four-set. Merge the
other two triangle classes into a star at their common vertex
on the matching. This again saves four colors.

## At most three larger cores

One core alone cannot give cover number six. Two must have sizes
$44$ and be disjoint, forcing $z=1$ and the [excluded four-block
case](Lower-Two-Fours.md#theorem). Three cores with just one
four-set must have sizes $234$ or $334$ by the cover bound. The
first has $D=6$, contradicted by the [three-block matching](Lower-Three-Blocks.md#theorem).
The second is excluded by [the split-edge price](Lower-Split.md#one-double-entry).
This proves the theorem.

## Assigning the repairs

For each class keep its transversal four-sets. At a deficient
four-set with a five-extension choice take just one of these.
The other deficient sets have at least two choices, all with four
extensions. Specify **one** class in advance. At every remaining
four-set one can avoid assigning it to this class. In that class the
[permutation bound](Lower-Nine.md#permutation-bound) then applies,
even if its unrestricted four-extension record has large error.
The [126 required removals](Lower-Extension.md#theorem) still
apply to these simultaneous selections.
