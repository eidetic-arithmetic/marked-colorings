# Exterior rank pays for conflicting extension choices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The rank bound

In a maximal intersecting family $F$ of $k$-sets on $n\ge2k$ points,
$k\ge2$, take the $(k-1)$-sets meeting all members and any selection of
$(k-1)$-sets with exactly $k$ extensions in $F$. Join disjoint sets.
Let $A$ consist of the nonisolated vertices, $r=|A|$, and let $d$ be
the fewest deletions making the record intersecting. Equivalently $d$
is the vertex cover number.

Represent points by real vectors in dimension $2k-2$ with every
$2k-2$ independent. Write $v_X$ for their exterior product on $X$
in any fixed order. Identify the top exterior power with the real
numbers. Then
$$
 d\ \le\ \operatorname{rank}\big[(v_X\wedge v_Y)_{X,Y\in A}\big]
 \ \le\ \dim\langle v_X:X\in A\rangle
 \ \le\ \binom{2k-2}{k-1}.                                    \tag{1}
$$
In fact for **every point $x$**
$$
                   d\le \dim\langle v_X:X\in A,\ x\notin X\rangle .
                                                                    \tag{2}
$$
At rank five these are bounds in dimension eight. Thus a budget
for the exterior rank of the active four-sets off a point already
bounds the number of deletions, with no factor lost for converting
rank to a matching or a cover.

Here is the [nine-point decomposition](Lower-Nine.md#active-four-sets)
in general rank. No transversal can have a disjoint neighbor, since
every record has at least $k$ extensions. Each $X\in A$ therefore
has exactly $k$ extensions, on the points of the unique member $E_X$
missing $X$. Such a member exists by maximality and must contain
every extension point. For disjoint $X,Y$ among the records, some
extension of $Y$ misses $X$, so $E_X=Y+i$ and similarly $E_Y=X+j$.
Since these members meet, $i=j$. Thus every edge lies in one block
on $X\cup E_X=Y\cup E_Y$, of size $2k-1$.

Consequently the graph has maximum degree $k$ and no four-cycle.
Within a block two distinct vertices together use at least $k$
points, leaving room for at most one common neighbor. Every induced
subgraph on $s$ vertices has a cover of size at most $ks/(2k-1)$,
by keeping all sets through a most frequent point separately in
each block.

## A matrix estimate

Let $M$ be a real square matrix of order $s$ whose nonzero entries
include a permutation, with at most $k$ per row and any two rows
sharing at most one nonzero column. Then
$$
                          \operatorname{rank} M\ge ks/(2k-1).
$$
We may scale rows and columns so that their squared norms converge
to one. Indeed normalize rows, then columns, and repeat. After the
first normalization the absolute product on the fixed permutation
never decreases, by arithmetic and geometric means on the squared
norms whose sum is $s$. This positive product is bounded above by
one, so the successive factors tend to one. Equality in the means
inequality and compactness force all the norms to tend to one.
Take a convergent subsequence. Its limit $L$ has the same zero
constraints and rank at most the original rank.

Put $G=LL^{\mathsf T}$. Since there is at most one common column,
$$
 \operatorname{tr}G=s,\qquad
 \operatorname{tr}(G^2)=s+\sum_j\sum_{i\ne h}L_{ij}^2L_{hj}^2
             =2s-\sum_{ij}L_{ij}^4\le (2-1/k)s .
$$
Cauchy–Schwarz on the eigenvalues gives the result.

To apply this when the graph need not have a permutation, choose
an independent set $I$ maximizing $|I|-|N(I)|$, allowing the empty
set. Put $J=N(I)$ and let $R$ be the remaining vertices. There is
a matching from $J$ into $I$, since a deficient subset of $J$
would allow deleting its neighbors from $I$ and increasing the
difference. Also the adjacency matrix on $R$ contains a permutation.
Indeed a Hall witness $S\subseteq R$ with $|N_R(S)|<|S|$ gives an
independent set $S\setminus N_R(S)$ with strictly fewer neighbors
than vertices in $R$. Adding it to $I$ contradicts maximality.

The nonzero entries of the matrix in (1) are exactly the graph
edges. Apply the estimate on $R$ and to the square submatrix on
$J$ and its matched vertices in $I$. The ranks contribute additively,
the second twice. In fact use a nonsingular minor of the second
submatrix and its transpose, together with a maximal nonsingular minor
on $R$. Order the rows by $I,R,J$ and columns by $J,R,I$. The resulting
block matrix is lower triangular since $I$ has no edges to $I$ or
$R$. Hence the rank in (1) is at least
$$
              \frac{k}{2k-1}(|R|+2|J|)\ge
              \frac{k}{2k-1}|R|+|J|\ge d ,
$$
as $J$ and a cover on $R$ suffice. The other inequalities in (1)
follow from the exterior pairing.

## Omitting a point

In blocks containing $x$ discard every $X$ missing $x$, leaving
intersecting records there. Each discarded product $v_X$ has a
dual witness $v_{E_X-x}$, pairing nontrivially with it and killing
all other products in (2). Indeed the sets $E_X$ are distinct.
If two were equal, a neighbor of one vertex, contained in that
common member, would also be a neighbor of the other vertex.
Thus both would lie in one block and be identical. By uniqueness of
the member missing each record, every other record meets $E_X$,
hence meets $E_X-x$ when off $x$.

Thus the discarded products are independent modulo the span coming
from blocks not containing $x$. On those blocks apply (1), which
works with any subcollection of blocks. This proves (2).
