# Looking outward from the site of five marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $T$ be five designated points with arbitrary nonnegative integer
weights totaling $W$, and let $U$ be $m\ge9$ ordinary points.
Suppose $m-4+W$ names supply $1+e(S)$ on five-sets with disjoint
palettes at disjoint sites. Keep exactly the demand on each site,
write $L$ for the $W+1$ names at $T$, and let $O$ be the remaining
$m-5$ names.

For $A\subseteq U$ let $Y(A)$ be the names **outside $L$** seen
on the five-sets of $T\cup A$. There are disjoint ordinary traces
$X,B$ with $|X|=4$ satisfying one of
$$
\begin{array}{c|c}
  |B| & Y(X)=Y(B)\\ \hline
  3 & \text{the same two names}\\
  4 & \text{the same three names}.
\end{array}
$$
In fact for every order of $U$ one can require that the two traces
contain five points alternating between them in that order.

This uses the actual palettes on **all** sites inside each of the
two grounds. In particular it applies to any trimming to exact
demand. All ordinary sites use names of $O$. The obstructing
traces have sizes below five.

## Complementary placements of the marks

For disjoint $A,B\subseteq U$ with $|A|+|B|\ge5$ one has
$$
                        Y(A)\cup Y(B)\ne\varnothing .
$$
Indeed choose five ordinary points from their union. Extend the
two parts to five-sets by complementary subsets of $T$. The sites
need $W+2$ names and only $W+1$ are in $L$. If either $A$ or $B$
has size at least five the two lists differ, since the name at a
five-set of that side is unavailable on the opposite ground.

Fix $c\in O$ and call a trace active if $Y(A)\subseteq\{c\}$.
For an active triple $A$ write $M_{ij}(A)$ for the palette at
$A+i+j$, where $i,j$ are marks. For an active pair $F$ write
$N_{ij}(F)$ for the complement inside $L\cup\{c\}$ of the palette
at $F\cup(T\setminus\{i,j\})$. Thus
$$
                 M_{ij}(A)=N_{ij}(F) \qquad (A\cap F=\varnothing).
                                                               \tag{1}
$$
Indeed the two actual palettes exhaust $L\cup\{c\}$.
Write $M(A)$ for the tuple of all ten entries.

## Only two tuples in the presence of disjoint triples

If there are disjoint active triples $A,B$, then their tuples
are different. Otherwise we have a coloring of the pairs of
marks, using disjoint palettes at disjoint pairs with demand
$1+w_i+w_j$. On a five-cycle of the marks each name can occur
on at most two edges, but the demand is $5+2W>2(W+2)$.

Every active triple $R$ has one of **these same two tuples**.
It meets at least one of $A,B$ in at most one point, say $B$.
Take a pair of $B$ disjoint from $R$ and use (1) twice to get
$M(R)=M(A)$. In particular every two disjoint active triples
use opposite tuples.

Give each active triple a decision, either toward itself or
toward the opposite pair. If there are disjoint active triples,
prefer the tuple with more entries containing $c$, breaking ties
in a fixed order. Decide toward the triple if it has the preferred
tuple, and away otherwise. If there are no disjoint active triples,
decide toward the triple just when its tuple uses $c$ somewhere.

In either case the decisions agree for equal tuples. They always
allow the actual use of $c$ on the indicated side of a disjoint
active triple and pair. Indeed if $Y(F)$ is empty then $c$ occurs
in every entry of $M(A)$, and the other tuple, if present, cannot
use $c$ since every pair of marks has a disjoint pair. If $Y(A)$
is empty then $M(A)$ does not use $c$. In the case of two tuples,
one of the two representative triples of the preceding paragraph
meets $A$ in at most one point. A pair of $A$ disjoint from that
representative has empty list as well. By (1) the representative
uses $c$ in every entry. This proves the asserted decision also
when $Y(A)$ is empty.

## Chains in increasing order of size

Work modulo two on signed faces $\sigma=(A,B)$ of $U$, as in
[alternating pairs](rainbow-pairs.md#signed-faces-and-alternating-words).
This time we send the faces themselves to chains, in increasing
order of size. Use four auxiliary symbols and the names $O$, in
all $m-1$ symbols. As usual a simplex can use either sign of a
symbol but never both. Reversal of the two sides must reverse
signs in every image.

On faces of size at most four take the subdivided simplicial
images from this labeling. Give a face of size $j$ symbol $j$
with the sign of its least point. Write $D$ for the full top
cycle of the signed complex on these four auxiliary symbols.
For a face of size five, the sum of the images on its boundary
is $D$ if the five signs alternate, and zero otherwise.
Indeed the sum is a top cycle. To count its facet with signs
$+,-,+,-$ in order of increasing size, the least points in
the flag of faces must be strictly decreasing. Thus on a
four-point facet of the original boundary this term occurs
exactly once if its signs alternate starting negative, and
never otherwise. The [end-deletion identity](rainbow-pairs.md#signed-faces-and-alternating-words)
gives the result.

For every $\sigma$ of size $s\ge5$ use an image $D*F_\sigma$,
the join of $D$ with an $(s-5)$-chain on the names $O$.
Permit positive names in $Y(A)$ and negative names in $Y(B)$.
These complexes grow under enlargement. At size five we need
augmentation one for alternating signs and zero otherwise.
At larger sizes we need
$$
                   \partial F_\sigma=\sum_{\rho\lessdot\sigma} F_\rho .
                                                               \tag{2}
$$
These conditions give the required boundary rule for the joins.
We take zero on all faces containing no alternating five points.

At size five with alternating signs choose a single vertex.
There is a name available by the complementary placements.
The sides have sizes three and two. If just one name $c$ is
available between them, choose its sign by the decision above.
Otherwise choose any available vertex, respecting reversal.

At size six the sum in (2) has even augmentation. At larger
sizes it is a cycle since each second deletion occurs twice.
When the two lists differ the target is a cone. For equal lists
of size $h$ the target is a sphere of dimension $h-1$, so only
$h=s-5$ can obstruct filling. No equal lists occur with a side
of size at least five.

At $s=6$ and $h=1$ all the relevant traces are active for the
same $c$. With sides of sizes four and two, every alternating
five-point face uses the same triple decision, by (1) with
the fixed pair. With sides of sizes three and three, opposite
triple decisions give the same signed vertex. Thus the required
sum is zero. The only other possible obstructions are just the
two configurations of the theorem.

## Why some boundary fails

If neither configuration occurs with alternating five points,
the construction gives an equivariant chain map preserving
augmentation from the signed sphere on $m$ points to the one
on $m-1$ symbols. For completeness, fix an order of the points.
On the first $j$ points sum the signed facets having the last
point positive. The boundary of this sum is the corresponding
sum on $j-1$ points plus its reverse. Its image on one point
is a vertex. By the [alternating count](rainbow-pairs.md#counting-interlacing-pairs)
the parity of alternating terms of either starting sign in
the images stays odd. The image at $j=m$ vanishes by dimension,
a contradiction.

## Coupling to the ordinary coloring

Here is a stronger alternative. Write $p=m-8$ and let $f$ be the
chosen name of each ordinary five-set. Let $P(A)$ consist of
the names of the ordinary sites avoiding $A$. In particular
$$
                         Y(A)\subseteq O\setminus P(A).
$$
For every order one can find disjoint traces $X,B$ containing
alternating five points, with $|X|=4$, of one of these two types.

1. **A triple opposite the four-set.** $|B|=3$ and
   $Y(X)=Y(B)=C$ of size two. Both $P(X)$ and $P(B)$ equal
   $O\setminus C$.
2. **A rainbow pair.** $|B|=4$ and
   $$
       f(X+u)=f(B+u)\qquad (u\in U\setminus(X\cup B))
   $$
   are $p$ distinct names. They constitute both $P(X)$ and
   $P(B)$. Of the remaining three names in $O$, each of $Y(X)$
   and $Y(B)$ uses at least two.

To prove this, suppose the first type absent. Use the construction
through size seven. On a size-seven face containing five alternating points with
$Y(A)=Y(B)=C$ of size two, some side, say $A$,
has a name $c$ in $O\setminus(C\cup P(A))$. Add just $+c$
to the allowed list here and cone. Make opposite choices on
reversal. In particular all ordinary symbols used on the positive
side are still absent from $P(A)$, and likewise for the negative
side.

### A boundary from each direction

Subdivide the signed sphere on $U$ by chains of faces. Temporarily
omit the vertices corresponding to faces of size eight. Map the
remaining chains as follows, still with coefficients modulo two.

* On a flag below size eight, select the least point with its
  sign from each face in the flag. Take the resulting simplicial
  image, zero for degeneracies, and then apply the chain map
  just constructed through size seven.
* Above size eight each face has an ordinary five-set on at
  least one side. Label the face by the name of one such set
  with its side's sign, respecting reversal. Use simplicial
  images on flags as in the
  [dual construction](rainbow-pairs.md#images-of-the-dual-cells).
* For a mixed flag take the join of the two image chains.
  This is allowed since a positive ordinary name below is
  absent from the ordinary sites avoiding its positive trace,
  and all negative labels above come from such sites. The same
  holds on reversing signs. Drop joins with repeated vertices.

These choices commute with boundary. For the last assertion,
simplicial join on a common vertex set is multiplication in the
square-free exterior algebra over $\mathbb F_2$, with augmented
boundary the derivation sending every vertex to one. Thus the
boundary identity holds also when some products vanish.

The link of an omitted vertex $\sigma=(X,B)$ is the join of the
subdivision of its boundary and the subdivided signed sphere on
the $p$ remaining points. Its image is the join $Z*R$ of the
lower and upper images of their fundamental cycles, of dimensions
six and $p-1$. Below, the vertex selection takes the subdivision
back to the original boundary chain. Indeed in any face exactly
one full flag selects distinct points, adding them in decreasing
order. Above, $R$ uses only ordinary names.

At least one such link maps to the nonzero top cycle on the
$m-1$ target symbols. Otherwise one could extend the chain map
equivariantly over all omitted stars. In detail, a sphere of
dimension $m-2$ allows fillings in every lower dimension, using
the augmentation condition in dimension zero. Extend over the
proper faces of each cone first. Over its top simplices the
only obstructions are copies of the top cycle. Their sum equals
the image of the link, since internal facets cancel. One can
toggle the two obstructions on adjacent top simplices by adding
the target top cycle to the image of their shared facet. The
facet adjacency graph of the link is connected, so if the sum
vanishes all can be cleared. Distinct omitted vertices are
incomparable, hence these choices can be made independently in
opposite pairs. This would give the impossible chain map from
the preceding section, composed with subdivision on the source.

### Reading the two factors

For a link mapping to the top cycle, every target symbol occurs
in both signs. The factors must use disjoint symbol sets, since
no opposite signs occur across the factors. Each factor needs
at least its dimension plus one symbols. This exhausts the
$m-1$ available, with seven below and $p$ above. Each factor
is the full top cycle on its symbols. The lower seven consist
of the four auxiliary symbols and three ordinary ones.

No side of $\sigma$ can contain five points. The name of a
five-set on one side could not occur with the opposite sign
above or below. Thus both sizes are four. The lower factor is
nonzero, so the traces contain alternating five points. Each
lower ordinary name is missing from both $P(X)$ and $P(B)$
because both signs occur below.

At an upper vertex adjoining just one signed point $u$ to
$\sigma$ the label is forced, namely $+f(X+u)$ or $-f(B+u)$.
In fact the upper degree is exactly that of this vertex map on
the unsubdivided sphere. On each flag all chosen labels, including
those obtained by selecting a signed point at each step, come
from sites on the respective sides of the largest face. Their
union is therefore a simplex on the same $p$ symbols. This gives
the [straight-line homotopy](rainbow-pairs.md#both-sides-full).
Nonzero degree forces all positive names distinct, and comparison
with the negative names at different points forces the claimed
equalities. This proves both assertions about $P$.

Finally, if a positive lower ordinary name does not come from
$Y(X)$, it must have been added at size seven, where the original
positive list had size two. In either case the occurrence of
three positive ordinary names below forces $|Y(X)|\ge2$.
The negative argument is identical. This proves the alternative.

[Filling a circle](five-bridges.md#theorem) strengthens the
first case. Among traces using only the two names outside $L$,
every triple with an opposite four-set must have a pairwise
intersecting family of triples disjoint from it.
