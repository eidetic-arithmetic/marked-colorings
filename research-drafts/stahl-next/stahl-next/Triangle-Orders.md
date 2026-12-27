# Triangle losses across all twelve orders

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $10\le n\le27$ points with unit marks and at most one double,
of total mass $W\le10$, take $n-9+W$ families. Each is a star or
a triangle (five-sets using at least two points of a specified triple).
Allow arbitrary repetitions and any number of triangles. Then
$$
\sum_{|S|=5}\left(1+e(S)-\#\{F:S\in F\}\right)_+\ge81.
$$
Four disjoint triples on thirteen points attain equality. Add a star
per new point and one per weight unit to attain it at every larger
order for every allowed weight vector. Thus in any actual saving,
replacing each class independently by its best star or triangle must
discard at least 81 incidences in total.

At **sixteen** we can charge a substantial part of this distance to
the small classes alone. In a minimum-mass first failure use the maximal
classes of [the size classification](heavy.md). For every class of size
at most 936 choose a star or triangle independently. Count the members
of that class outside its choice and sum over these small classes only.
The following are lower bounds, including for a double when allowed.

| mass | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|
| discarded incidences | 27 | 22 | 16 | 21 | 29 |

Mass ten was [excluded separately](Sixteen-Triangles.md). The table
does not assert feasibility at any mass.

## Removing stars

Cancel each available star against a unit at its center until no further
cancellation is possible. With $w$ mass and $t$ triangles left there are
$n-9+w-t$ remaining stars, all centered away from positive weights.
Delete their centers, padding with ordinary points to delete one distinct
point per star, stopping at ten points if necessary. This is possible
since at most ten points carry weight. On ten points each complementary
pair loses at least one incidence. On eleven use [85 losses](losses-eleven.md).
Otherwise we have $m=9+t-w$ points with triangles only. Pad restricted
triples to triples, which can only increase coverage.

## Avoiding pairs and triples

Write $A(n,t,b,k)$ for a lower bound on the number of $k$-sets avoiding
all $b$ specified pairs and using at most one vertex of each of $t$
specified triples. Count edges with multiplicity in the resulting graph
of $3t+b$ edges. The [recursion](triangle_orders.py) takes the union
bound (correcting the triple count for sets containing all three vertices)
and the following complementary tests.

Choose a maximum-degree vertex in $i$ triples and $j$ pairs. Its degree
$D=2i+j$ is at least average. At equality all degrees agree, so when
$b>0$ choose a pair endpoint. Splitting according to this vertex gives
$$
A(n-1,t-i,b-j+i,k)+A(n-1-D,t-i,b-j,k-1).
$$
Indeed the omitted vertex leaves one pair per incident triangle. When
included, avoid all its neighbors and pad their number up to $D$ if
possible. A negative ground size contributes zero. Surviving constraints
can be padded back to their original sizes. On grounds too small to pad
a triple, the direct pair bound subtracts three per triple, which still
suffices. Also each independent $(k-1)$-set extends in at least
$n-(k-1)(D+1)$ ways. Multiply by the previous lower bound when positive,
divide by $k$ and round up. Minimize the stronger test over possible
$i,j$. This recursion retains the fact that deleting a vertex of a
triangle leaves a specific forbidden pair.

## Simultaneous demands

Let $L(n,k,t,b,h,s)$ bound loss for constant demand $h$ with $t$
triangles, $b$ pairs (hit by containing both points), and $s$ singleton
stars. Always use total demand minus total capacity as one bound.
Without stars use $hA$. For $h=1$ delete all star centers, giving
$A(n-s,t,b,k)$. Otherwise choose a star center with multiplicity $i$.
On sets omitting it, retain $s-i$ stars. On sets containing it reduce
demand by $i$ and retain $s-i$ stars.

**In this last split the triangle and pair constraints need care.**
If the center belongs to $x$ triples and $y$ pairs, omission leaves
$t-x$ triples and $b-y+x$ pairs. Inclusion leaves $t-x$ triples and
$b-y$ pairs, and we allow $2x+y$ extra stars on the remaining vertices
of incident constraints. This overcounts a hit when both other vertices
of a triple occur, which is safe. Minimize the sum over $x,y,i$. It
suffices to try $i\le h$ since larger values already make the inclusion
term zero and allowing spare stars on omission is safe.

Let $w$ now count marked points, $z$ count doubles and $r=m-w$. Group
triples by the number of marks they contain, with counts $a,b,c,d$ in
order. The ordinary layer contributes at least $A(r,a,b,5)$.
For the layer with a single specified mark of weight $1+z'$ let $x,y$
count incident triples of types $b,c$. Its loss is at least
$$
L(r,4,a,b-x,2+z',2x+y).
$$
Minimize the sum jointly, allocating $b$ and $2c$ incidences across
the marks. For each layer with $i\ge2$ marks subtract total capacity
from demand, flooring at zero. A triple with $j$ marks hits sites
choosing $x$ of those marks and $y$ of its ordinary points with
$x+y\ge2$. The count for this choice is
$$
\binom jx\binom{3-j}y\binom{w-j}{i-x}\binom{r-3+j}{5-i-y}.
$$
For exactly two marked points use also the stronger joint calculation.
Every type $c$ triple uses both marks. The layer using both therefore
contributes at least $L(r,3,a,0,3+z-c,2b)$, and each single-mark
layer has $y=c$. Take the larger of the two lower bounds.

The checker loops over all compositions unless total capacity alone
suffices. Only four cases need a separate count. All have one marked
point. The [direct check](triangle_one.cpp) adds the $a$ ordinary
triples and then $b$ marked triples, maintaining sorted incidence masks
on ordinary points. Within a block of identical masks choose the first
available points, since permutations inside it preserve every earlier
triple. The bit mask of rows occurring twice or more in a five-set
gives its exact coverage. Stop counting at 105.

| $m$ | weight | $a$ | $b$ | leaves | certified floor |
|---:|---:|---:|---:|---:|---:|
|13|1|2|3|4805|105|
|12|2|1|4|2787|105|
|13|2|2|4|101573|105|
|14|2|3|4|5953795|105|

## Charging only small classes at sixteen

Let $j$ small classes be approximated by triangles. Replace every other
small class by its chosen star. For capacity bookkeeping only, count
each such small star as an extra HM class. This increases its size bound
from 936 to 1156 and gives it one free repair, so it weakens the test.
Count **all** discarded small incidences separately. Approximate actual
large families at their designated centers. Use $u,d,a$ in the sense of
[the paid-center count](paid-centers.md), including the extra HM entries.
Then $u+d+a+j=7+W$. Use [the large-class list](link.py) and retain
only capacities totaling at least $4368+1365W$.

On the final $m$ points each HM entry allows one repair and a four-leaf
entry at most $m-4$, always capped by original diversity. For the
other large entries the bound is $m-3$. Here is a direct check of the
latter point. For at least three exceptions remove their common triple.
Two vertices cover the remaining graph. Write $a',b'$ for their numbers
of outside neighbors, $k$ for the number shared, $e$ for the edge
between them. When one outside degree vanishes the edges form a star.
Otherwise the [boundary checker](triangle_boundary.py) uses the necessary
condition $P+g>66$ from [the classification](heavy.md), with $P$ the
number of four-vertex covers and $g$ the edge count, to obtain $k+e\le2$.
Every induced subgraph thus has at most as many edges as vertices,
including when just one covering vertex survives. This proves the bound.

Two refinements matter when the triangles are disjoint and the residual
mass is zero. With three triples on twelve points any independent
four-set uses at least one triple and has at most six independent
extensions. With four on thirteen it uses at least three triples and
has at most three extensions. Thus each four-leaf class repairs at most
six or three sites respectively. In the second case the other large
non-HM classes repair at most six by the two-four-set cover. The
corresponding losses are 108 and 81 by counting independent five-sets.
If triples overlap, apply the vertex split for $A$ at a repeated point.
The two terms together are at least 156 for three triples (multiplicity
two or three) and 141 for four (multiplicity two through four).

The checker maximizes repair allowances subject to capacity, including
all $10\le m\le\min(16,9+j)$ and using ten for $j=0$. Subtract from
the loss floor, using also the [earlier unit table](Sixteen-Triangles.md)
when applicable. The two split cases use separate allowances. The
difference must be supplied by discarded small incidences. The minimum
over these choices gives the stated table.

## Replay

Run from this directory, with assertions enabled.

```sh
python3 -B triangle_orders.py
g++ -O3 -mpopcnt triangle_one.cpp -o /tmp/tri-one
/tmp/tri-one
python3 -B triangle_boundary.py
```

The compiler flag is optional on machines without x86 POPCNT. The last
check also uses the earlier six-triangle enumeration. No restriction
on the diversity of an arbitrary small class follows from this proof.
