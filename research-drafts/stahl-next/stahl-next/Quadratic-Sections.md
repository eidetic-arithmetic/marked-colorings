# One section on two blocks suffices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Quadratic paths](Quadratic-Paths.md) ·
[The tight-path formulation](Two-Spare-Paths.md#a-tight-path-version)

## The result

Let $h$ be an antipodal binary coloring of the $m$-sets of $2m$ points.
Split the points into two blocks $A,B$ of any sizes. Take **one**
section in which the numbers selected from each block are as close to
half as possible. For odd sizes take either choice of the block to
round up.

**Theorem.** If on this section $h$ is a polynomial of degree at
most two over $\mathbb F_2$ in the point indicators, there is a
one-change geodesic to a complement. It suffices that the section
be quadratic on each cube of disjoint within-block exchanges.
In particular all other sections may be arbitrary subject to
antipodality.

This includes the following classes in every dimension.

* For each count $t=|X\cap A|$ use any quadratic $Q_t(X)$, allowing
  the pair coefficients to vary with $t$.
* Use any cubic of the form $Q_0+LQ_1$ with $Q_0,Q_1$ quadratic
  and $L$ affine. Take $A$ to be the support of the linear part
  of $L$. This includes cubics with all their top-degree terms
  coming from a single linear factor.

There is also a version for **arbitrary**, possibly non-antipodal,
binary colorings of the $k$-sets of $2k+1$ points. Split the points
into two blocks and keep the section taking the floor of half of
each block. The same quadratic condition on this section gives
$k+1$ successive length-$k$ windows on $2k$ distinct points with
at most one change.

## Products of balanced layers

Let $g$ disjoint blocks each have positive even size. Use sets taking
exactly half of each block, and assume $h$ is quadratic on every
matching cube obtained by pairing within blocks. All complements
here are taken on the union of the blocks. A shortest path to a
complement uses each point once, always exchanging within a block.
We have the following bounds.

* Some such path has at most $g$ changes.
* If $D(X)=h(X)+h(X^c)$ varies, some such path has at most $g-1$
  changes.

For $g\le2$ it follows that **one complementary pair of different
colors** suffices for a path with at most one change. Indeed if $D$
is constant it must be one in this case, so the first bound and
parity suffice.

Use the [order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
on one matching. Its graph $G$ has the pairs as vertices and
quadratic interactions as edges. Each component with all degrees
even requires a fixed parity of changes and can realize zero or one
according to that parity. Each component with an odd degree can
realize zero. All these choices can be made simultaneously.

The comparison of graphs under replacement of two pairs from the
same block works as in
[the single-layer argument](Quadratic-Paths.md#comparing-the-graphs-of-different-matchings).
Here are the details needed for products. A function affine on
every matching cube has a constant difference at each within-block
pair. Indeed, change any other selected point within its own block.
This gives a square in a matching cube, and the choices of all
other points are connected by such changes. The differences in each
block have the form $\lambda_a+\lambda_b$ for point labels there,
by the triangle identity in that block. Blocks of size two have
just one difference. Apply this reasoning to $D$, which is affine
on every matching cube. When it varies, retain a prescribed pair
with nonzero difference in every matching considered below. That
pair has odd degree in $G$, by the formula for a quadratic on the
cube. If $D$ is constant no pair is prescribed.

For any matching pair $k$, the difference of $h$ in direction $k$
is affine on every remaining matching cube. The same reasoning
on the smaller blocks gives point labels for its differences.
Hence the adjacency of $k$ to $ab$ is of the form
$\lambda^k_a+\lambda^k_b$, independent of the rest of the matching.
In particular for a replacement of $i,j$ by $i',j'$ in one block
the adjacent bits at $k$ satisfy
$$
                  G_{i'k}' +G_{j'k}'=G_{ik}+G_{jk}.
$$
The graph on all unaffected pairs is unchanged.

## Charging components to distinct blocks

Minimize the number of components, then maximize the sum of squares
of their sizes, then minimize the number of isolated pairs with
nonzero difference. For each component with edges select one vertex
whose deletion leaves the component connected, avoiding the
prescribed pair. Such a vertex exists by taking leaves of a
spanning tree. Also select every isolated pair with nonzero
difference.

**All selected vertices belong to distinct blocks.** Suppose two
selected vertices $i,j$ from distinct components are in one block.
Replace these pairs by either other pairing of their four points.
Every nonempty remainder of the two components still attaches
to at least one of the two new pairs by the adjacent-bit identity
at an old neighbor. Thus the two new pairs must remain disconnected
and meet no other component, by minimality. Each nonempty remainder
is connected, so it attaches to just one new pair.

Write $i=ab,j=cd$. When going from $ac,bd$ to $ad,bc$, the adjacency
of the new pair containing $a$ to each $k$ changes by $G_{jk}$.
Thus the attachment of the first remainder is unchanged, and that
of the second is reversed. If both remainders are nonempty, one
choice attaches them to the same pair, increasing the sum of
squares. If only the first is nonempty, name the points so that
the two possible new isolated pairs are $ac,ad$. Their differences
sum to that of $cd$ by comparing the colors with $b$ present and
the other pairs fixed. Since $cd$ had nonzero difference, we can
replace it by a pair with zero difference.

Finally if both pairs are isolated, every pairing on their four
points keeps both pairs isolated. With the other choices fixed the
resulting function on two-sets of these four points is affine on
every matching cube. It is a constant plus the sum of point labels,
by the difference argument above. Each of $ab,cd$ has different
labels at its ends, so pair equal labels instead. In both cases
involving isolated pairs the other isolated differences remain
unchanged by using a common transversal of the old and new pairings.
This contradicts the third optimization and proves the assertion.

Consequently at most $g$ components need a change. When $D$ varies,
one of the selected vertices belongs to the component with the
prescribed odd degree, which needs no change. This proves the
two product bounds.

## Sections with odd block sizes

For the antipodal theorem, if the two blocks are even, the section
is a balanced product with $D=1$ and we are done. Empty blocks can
be discarded.

For odd blocks write $|A|=2r+1$, $|B|=2s+1$ and take the section
with $r,s+1$ selected. For any $a\in A,b\in B$, require $a$ absent
and $b$ present. Removing $a,b$ gives the balanced product on the
remaining points. If one such restriction has a complementary pair
of different colors, take its path with at most one change and
finish by exchanging $b$ for $a$. The full number of changes is
odd and at most two.

Otherwise the coloring is constant on this section. Indeed represent
a set by its $r$ selected points of $A$ and its $s$ **omitted**
points of $B$. Two such pairs disjoint in both coordinates are a
complementary pair of one of the restrictions, so they have equal
colors. If one coordinate makes a single exchange and the other is
unchanged, both endpoints have a common disjoint neighbor in both
coordinates, since the unions have sizes at most $r+1,s+1$.
Such exchanges connect the section, including when a coordinate is
empty. A path in any restriction and the final exchange now suffice.

For $2k+1$ points let the sizes be $2r+1,2s$. Omit a point of the
odd block, obtaining a balanced product. Once again a restriction
with some differently colored complementary pair suffices. Otherwise
write a set in the section as $(U,V)$ of sizes $r,s$. We have
$$
             h(U,V)=h(U',V^c)\qquad\text{whenever }U\cap U'=\varnothing.
$$
The common disjoint neighbor argument in the odd block shows that
the color depends only on $V$ and is invariant under complement
there. On that one balanced layer the product bound gives at most
one change, hence zero. Make the exchanges in the odd block
arbitrarily. This is a geodesic on $2k$ points with at most one
change and therefore gives the required windows.
