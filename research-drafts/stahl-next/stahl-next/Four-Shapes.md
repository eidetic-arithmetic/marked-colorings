# The possible positive shapes at type 421

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The reduction

Use the [exterior and active swap hypotheses](Triple-Shapes.md#the-reduction)
with at most 89 misses. Take components under swaps preserving
exterior classes. Use the [shared-column accounting](Shared-Columns.md#a-four-class-and-a-pair),
with the [singleton discount](Active-Erasure.md#savings-on-a-component)
when the singleton moves. The latter uses only the preserving
swaps and direct colored columns and needs no restrictions on
the inactive substitutions. These estimates use no payments
from other components.

**Besides the isolated preserving component, only nine shapes
of type $421$ can have positive excess.** In the table $H$
is the family of exterior four-classes and $J$ the family
of exterior pairs. Within each support label the points by
$1,2,4,\ldots$ and write their subsets as sums. The two
supports are disjoint. The singleton is fixed throughout.

| $H$ | $J$ | Forced misses |
|---|---|---:|
| $15,23,27$ | $3$ | 79 |
| $15,23,27,29$ | $3$ | 86 |
| $15,23,27,29,30$ | $3$ | 85 |
| $15,23,39$ | $3$ | 81 |
| $15,23,43$ | $3$ | 85 |
| $15,23$ | $3,5$ | 83 |
| $15,23$ | $3$ | 64 |
| $15$ | $3,5$ | 54 |
| $15$ | $3,6,12$ | 63 |

## The counts

As in [the fixed triple argument](Triple-Shapes.md#a-fixed-triple),
the two alternatives for active swaps give the product
and the mandatory misses in its opposite families.
A preserving swap to a singleton already gives negative
charge at each member if the singleton varies. By the
shared-column estimate a connected pair factor $J$ need
only be considered when it is a single edge, two adjacent
edges, or a path of three edges.

Write $n$ for the size of the support of $H$, $k+2$ for
that of $J$, and $r=9-n-k$ for the remaining points outside
these supports and the singleton. Write $f=|H|$, $d$ for
the number of triples in its lower shadow, and $g$ for
the number of four-sets in its support outside $H$ containing
such a triple. The product gives
$$
       (k+1)f+(k+2)g+\left(\binom{k+2}2-k-1\right)d
                         +r(k+2)d                              \tag{1}
$$
misses when the four size profiles are different. For repeated
profiles replace the affected terms by their maximum.
Indeed the four contributions are the members, the outside
neighbors in the first and second factors, and the sites
using one fixed point. Their respective sizes on the two
supports and the remaining $r$ points are $(n-4,k,r)$,
$(4,1,0),(3,2,0),(3,1,1)$.

Use the [block bounds](Component-Certificate.md#the-block-sizes)
for $f,d,g$, increasing the lower bound on $d$ if necessary
in the next step. The [short calculation](four_shapes.py)
gives the following candidates of cost at most 89, besides
$n=4,k=0$.

| $n$ | $k$ | Possible $f$ |
|---:|---:|---|
| 4 | 1 or 2 | 1 |
| 5 | 0 | 2 through 5 |
| 5 | 1 | 2 |
| 6 | 0 | 3 through 5 |
| 7 | 0 | 4 |
| 8 | 0 | 9 |
| 8 | 1 | 9 or 12 through 15 |
| 9 | 0 | 9 through 13 |

## When very few triples are available

We have
$$
                 d\ge 3n-8,\qquad
          f>n-3\ \Longrightarrow\ d\ge3n-6.
$$
Expose $H$ in connected order. After four triples at the
start, every fresh vertex uses three triples joining that
vertex to pairs of an earlier triple. Suppose there is at
most one extra triple in the entire shadow. Before inserting
any extra triple, every triangle of the graph of pairs in
the exposed triples is itself an exposed triple. This holds
initially, and at a new vertex all its earlier neighbors
are exactly the three points of its attaching triple.
The extra triple therefore closes no four-set with all four
triples present. Indeed each of its pairs would already
be in another face of such a four-set. Every fresh vertex
closes only its own attaching four-set. The total number
of four-sets supported by the shadow is consequently at
most $n-3$, proving both bounds.

For $n=6,f\ge4$ use $d\ge12$. At most
$K_3^+(20-12)=2$ four-sets then have no triple in the
shadow, so $g\ge15-f-2$. This gives
$f+2g+6d\ge98-f>89$ here. At $n=8,f=9$ the first screen gives
$g\ge24$. Together with $d\ge18$ this gives at least
90 in either case. For $12\le f\le15$ we need $d\le21$.
Indeed at $d\ge22$ we have $g\ge70-f-K_3^+(34)=39-f$,
so even $3g+d$ exceeds 89.
In a triple shadow on eight points of size at most 21 take
a vertex of minimum degree $e$, with $3\le e\le7$. There
are at most
$$
                    K_3^+(21-e)+K_2^+(e)\le11
$$
four-sets supported by it, by separating those avoiding the
vertex and those using it. Here $K_j^+$ is the clique form
of Kruskal–Katona. Finally at $n=9$ we have $d\ge21$, giving
$g\ge126-f-K_3^+(63)=52-f$ and $f+2g\ge104-f>89$.

For $n=6,7$ the remaining $f=n-3$ means the family starts
from one four-set and every step adds a fresh vertex to a
triple of a preceding member. There are just 28 and 280
ordered constructions respectively, counting repetitions.
The checker takes each distinct triple at each step. At
$n=6$ they give the two shapes displayed above. Indeed
the second member shares three points with the first and
the last attaching triple either is those three points or
uses just two of them. At $n=7$ the minimum in (1) is 92.
For $n=5$ all families of the same size are equivalent
under permutations. This proves the table.

~~~sh
python3 -B four_shapes.py
~~~
