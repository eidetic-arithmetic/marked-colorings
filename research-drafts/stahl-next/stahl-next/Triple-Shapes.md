# Twelve varying-triple cases for type 331

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The reduction

Use the active [exterior and swap conditions](Active-Only-Swaps.md#a-closed-system-theorem)
with at most 89 misses. Namely, at an active miss every exterior
vertex sees exactly two labels and unequal missing labels imply
a labeled pair. At each deletion the replacements giving another
active miss all have the same missing label, when any exist.
We impose no condition on inactive substitutions or their
intersections.

Connect active misses by swaps preserving exterior classes.
For a component of type $331$ in which at least one triple
varies, **only the twelve shapes in the final table can have
positive excess in the matching accounting**. This is before
any charge to inactive misses and simultaneous with the
[shared-column estimates](Shared-Columns.md). We give an
additional discount and two ways of counting disjoint sites.

## A fixed triple

The [two alternatives](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange)
apply to every swap. Thus a colored extension of the opposite
four-set at a deletion always gives a preserving swap, since
the other two representatives stay in their classes. Use the
[product argument](Pair-Graph-322.md#the-component-and-its-two-lower-bounds)
with $s=(3,3,1)$. Each factor $H_i$ consists of the possible
exterior classes of that color, covering its own support and
connected by exchanges.

If both triples vary, each lower shadow of a triple factor
contains two disjoint pairs. The singleton factor must then
be fixed, since otherwise the forced sets of color 3 include
a disjoint pair. But if both triples vary with fixed singleton,
the three-profile count in the product argument always reaches
90. To check this small bound, write $b_i$ for the support size
minus three on the two triple factors. For $b_1\ge b_2\ge1$
and $b_1+b_2\le5$ use
[the block bounds](Component-Certificate.md#the-block-sizes)
and the profiles in the product argument. The calculation is
included in the [checker](triple_shapes.py).

Thus take $P$ to be the fixed second triple and $U$ the set
of $L$ singleton choices. By [sharing columns](Shared-Columns.md#two-triples-and-a-singleton)
only $L=1,2$ need be considered. Let $Z$ be the other $9-L$
points and $H$ the possible first triples, supported on
$n\ge4$ points of $Z$. Put $f=|H|$, let $D$ be its pair
shadow and define
$$
       G=\{T\in\textstyle\binom Z3:T\notin H,\
                  T\text{ contains a pair of }D\}.
$$
The product and its opposite four-sets force the following.

* The $L f$ members $(Z-h)\cup(U-u)$, $h\in H,u\in U$,
  are active.
* Every $(P-p)\cup T$, $T\in G,p\in P$, is missed.
* Taking $h$ with two points of $P$ gives color 1, taking
  a pair of $D$ with $P$ gives color 2, and taking a pair
  of $D$ with two points of $P$ and $u\in U$ gives color 3.

The first two give a lower bound of $L f+3|G|$ on misses.

## An extra use of a reversed mark

In the [two-triple charge](Shared-Columns.md#two-triples-and-a-singleton)
we may replace $g_L$ by the following **larger discounts**.

| $d$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| $L=1$ | 0 | 792 | 1488 | 2100 | 2640 | 3120 |
| $L=2$ | 0 | 720 | 1340 | 1860 | 2280 | |

Let $C$ omit $i$ from its variable triple and $u$ the
singleton. Put $V=C+i$ and $d=d_i$, the number of $x\in C$
with $C-x+i$ in the component. Suppose at least one such
$x$ is paired to a point of $P$. At $V$ these incident
members omit $x$ with a point of $P$ and all disagree at
$u$. Their combined column charge there is one, since $u$
is paired to $i$ and that pair is not a singleton swap.
But the common column $V^c-u$ is the direct opposite of
$C$. Reversing at $C$ thus saves this whole charge. Each
such charge has just one source of this form, since $V,u$
determine $i$ on the matching. The group in question uses
the endpoint adding the variable-triple point, distinct
from the singleton endpoint in the earlier reversal saving.

For $L=1$ make exactly these reversals at the indicated
omissions. Their original three disagreements were neither
shared nor discounted, since the singleton is fixed and
$P$ has no swaps. The increase at the reversed row is at
most $4/5$, leaving a net $1/5$ on the event. This adds
$120(1-\binom{5-d}3/\binom53)$ to the discount for $i$.

For $L=2$ keep exactly the earlier reversal rule. It reverses
when the other point of $U$ is paired to a point of $P$,
with probability $3/5$. Conditional on this, two points of
$P$ remain to be paired among four positions including
the $d$ eligible ones. The extra discount is therefore
$360(1-\binom{4-d}2/\binom42)$. This proves the table.

## Additional misses by disjointness

For $L=1,2$ define
$$
       Q=\{T\in\textstyle\binom Z{5-L}:
                              T\cap h=\varnothing\text{ for some }h\in H\}.
$$
At every $T\in Q$, $u\in U$, $p\in P$, the site
$T\cup(U-u)+p$ can be colored only 2. Indeed it is disjoint
from the forced set $h\cup(P-p)$ of color 1 and from a
forced set of color 3 using two points of $h$, $P-p$ and
$u$. The new sites have exactly one point of $P$, so are
outside the two families already counted.

For $L=1$, each complementary pair in $Q$ gives three
additional misses, pairing the choices of $p$ with their
cyclic successors. For $L=2$ let $\nu$ be a matching size
in the disjointness graph between two copies of $Q$.
It gives $3\nu$ extra misses by the same argument, using
opposite singleton choices on the two sides.

## Excluding large supports

For $n\ge7$ the block bounds already leave only
$n=7,L=2,f\ge5$ and $n=8,L=1,f\ge10$.
For these two cases all of $Z$ is the support of $H$.

Write $d=|D|$. We have $d\ge2n-3$. Moreover
$$
                        f>n\quad\Longrightarrow\quad d\ge2n-1.
$$
Indeed expose the triples in a connected order. Each new
vertex contributes two edges of the pair shadow going
back to an earlier edge. Apart from the three initial
edges, at most one other edge is available if $d\le2n-2$.
Before this extra edge is inserted, the graph built so
far has no clique of size four and no induced cycle of
length four. Both facts follow by considering the last
vertex added. Thus the extra edge closes at most two
triangles, since common neighbors of its previously
nonadjacent ends form a clique of size at most two.
The other steps introducing vertices each close one
triangle. This gives at most $1+(n-3)+2=n$ triangles,
as required.

Use $K_k^+(m)$ for the Kruskal–Katona upper bound on
$(k+1)$-cliques in a family of $m$ sets of size $k$, and
$K_k^-(m)$ for the lower shadow bound.

At $n=8$ use $d\ge\max(15,K_3^-(f))$. If $f\ge15$ then
$d\ge16$. Indeed for $d=15$ there is a vertex of degree
two or three. Removing it leaves at most 13 or 12 edges,
giving at most $K_2^+(13)+1=14$ or $K_2^+(12)+3=14$
triangles in all. The forced profiles and disjointness
then give at least
$$
       168-2f-3K_2^+(28-d)+3\max(0,35-K_3^+(56-f))\ge90.
$$
The first clique bound counts triples with all pairs
absent. The second counts possible four-sets containing
no member of $H$. The last inequality for $10\le f\le56$
is included in the checker.

At $n=7$ take $f\ge8$. Then $d\ge13$, so at most
$K_2^+(8)=5$ triples have all pairs absent. The first two
profiles give at least $90-f$ misses. Put $q=|Q|$. We have
$$
               q\ge35-K_3^+(35-f),\qquad \nu\ge q-15
$$
for a maximum matching. For the second inequality use
Kőnig's theorem. In any independent set of the bipartite
graph the intersection of its two parts is an intersecting
family of triples on seven points, of size at most 15.
Their union has size at most $q$, giving the bound.

We also have $\nu\ge4$. Indeed $q\ge16$. If the simple
disjointness graph on $Q$ had no two vertex-disjoint edges,
then deleting one vertex would leave an intersecting family,
since triangles are impossible. By Erdős–Ko–Rado with its
equality case this would have to be a star of size 15.
But every complement of a member of $H$ has all four of
its triples in $Q$. If all but one member of $Q$ contain
a common point, each such complement must consist of this
point and that very same exceptional triple. This contradicts
$f>1$. The two disjoint edges give four matches in the
bipartite graph. Thus $3\nu\ge f$, using $\nu\ge4$ for
$f\le12$ and respectively $q\ge20,23,30$ for
$f\ge13,16,25$. This proves the large-support exclusion.

## Small supports

The [checker](triple_shapes.py) lists connected families of
triples on $4,5,6$ points and those on seven with at most
seven triples. Start with one triple, adjoining any triple
sharing two points with an existing one. At most one fresh
point is needed at each step. Sort vertices by degrees and
try all orders on the ties to remove isomorphic repetitions.
Keep the families covering the specified number of points.
Compute the profiles and discounts exactly. In particular
$d_i$ for the vertex $i$ of a variable triple $h$ is the
number of other triples containing $h-i$. Use a bipartite
matching by augmenting paths when $L=2$. It suffices to
find any matching in this step.

The table gives counts removed successively by the forced
profiles, by nonpositive charge, and by the additional
disjoint pairs. The final column counts the remaining shapes.

| $n$ | $L$ | Profiles | Charge | Disjointness | Left |
|---:|---:|---:|---:|---:|---:|
| 4 | 1 | 0 | 0 | 0 | 3 |
| 4 | 2 | 0 | 1 | 0 | 2 |
| 5 | 1 | 24 | 0 | 0 | 2 |
| 5 | 2 | 0 | 16 | 6 | 4 |
| 6 | 1 | 2011 | 0 | 0 | 0 |
| 6 | 2 | 1710 | 259 | 41 | 1 |
| 7 | 2 | 719 | 44 | 63 | 0 |

Represent a triple by the sum of its three bit values on
points $1,2,4,\ldots$. The last column below is the entire
component's upper charge. The miss count includes the
additional disjoint pairs.

| $L$ | $H$ | Misses | Charge |
|---:|---|---:|---:|
| 1 | $13,14$ | 68 | 11444 |
| 1 | $11,13,14$ | 78 | 14790 |
| 1 | $7,11,13,14$ | 76 | 16552 |
| 2 | $13,14$ | 55 | 5032 |
| 2 | $11,13,14$ | 63 | 3228 |
| 1 | $21,26,28$ | 87 | 16374 |
| 1 | $25,26,28$ | 84 | 15078 |
| 2 | $21,26,28$ | 81 | 6108 |
| 2 | $25,26,28$ | 66 | 3828 |
| 2 | $13,22,26,28$ | 86 | 4304 |
| 2 | $22,25,26,28$ | 86 | 2024 |
| 2 | $49,50,52,56$ | 71 | 944 |

~~~sh
leancap-run python3 -B triple_shapes.py
~~~
