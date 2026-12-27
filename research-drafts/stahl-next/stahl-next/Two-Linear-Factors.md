# Cubic colorings with two linear factors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Results

An antipodal binary coloring of the $m$-sets of $2m$ points has a
one-change geodesic to a complement whenever on that layer its
formula over $\mathbb F_2$ is
$$
                 Q_0+L_1Q_1+L_2Q_2,                             \tag{1}
$$
where the $L_i$ are affine and the $Q_i$ have degree at most two
in the point indicators. There is no restriction on the overlap
of the supports. On $2k+1$ points **any** binary coloring of the
$k$-sets of the form (1) has a tight path on $2k$ distinct points
with at most one color change.

Both results follow by taking blocks according to the pair of
coefficients of each point in $L_1,L_2$. There are at most four
nonempty blocks. When the counts in the blocks are fixed, both
linear factors are constant, so the remaining formula is quadratic.
We prove below that it suffices to know quadraticity on just
one section. On the section the actual hypothesis is quadraticity
on the cubes of disjoint exchanges within blocks.

## The antipodal result on a single section

Partition the $2m$ points into $g$ nonempty blocks. Fix a section
where each block contributes half its size rounded up or down,
and the total is $m$. Assume the coloring is quadratic on the
section in the sense above. It is arbitrary elsewhere subject
to antipodality. We prove the one-change conclusion when

* $g\le7$ and there are zero or two blocks of odd size, or
* $g\le6$ and there are four blocks of odd size.

If there are no odd blocks this is the
[balanced product result](Even-Mixed.md#from-component-parity-to-actual-paths).
Otherwise choose a distinguished point from each odd block, fixing
it present in the blocks rounded up and absent in the blocks rounded
down. The remaining section is a balanced product after deleting
the distinguished points. Blocks with nothing left can be ignored.
In the case of two odd blocks, take a path with at most one change
between complementary members of the product by that same result,
and exchange the two distinguished points at the end. This gives
an odd number of changes at most two. Here and in the next
paragraph the path between members of the product may leave it.

Now let there be four odd blocks. The two present distinguished
points form $R$, the two absent ones $B$. If for any such choices
the coloring on the balanced product has two equally colored
complementary sets, the balanced product result gives a
monochromatic geodesic there. With $R$ adjoined this has length
$m-2$, which [suffices](Cut-Paths.md#relation-to-instability-in-consensus).

In the remaining case every such balanced product has opposite
colors at complements. Thus on the original section the color
depends only on the choices in the even blocks. Indeed in an odd
block of size $2s+1$, record the $s$ points selected if rounding
down and the $s$ omitted if rounding up. Two records disjoint in
every odd block and complementary on the even blocks have opposite
colors, since the distinguished points can be chosen as the unique
unused point in each odd block. For a change of one recorded point
in one odd block, the two records have a common disjoint neighbor
in all odd blocks, using the complementary choice in the even
blocks. The union of the two $s$-sets has size at most $s+1$.
Therefore the two original colors agree. These changes connect all
the choices in the odd blocks.

The resulting function on the at most two even blocks is
antipodal. If there are none, the case is impossible. Otherwise use
the [two-block product bound](Quadratic-Sections.md#products-of-balanced-layers)
to obtain a one-change geodesic staying **within** their product.
Also exchange the remaining points in each odd block arbitrarily
within its balanced layer. For this path $U_0,\ldots,U_{m-2}$ on
the ground outside $R,B$, both $h(R\cup U_t)$ and $h(B\cup U_t)$
change just once, since $h(B\cup U_t)=1-h(R\cup\bar U_t)$ with
$\bar U_t$ the complement on that ground. The
[reverse interval argument](Reverse-Intervals.md#a-version-using-signs-alone)
now gives the result.

## A tight path on odd ground

For the $k$-sets of $2k+1$ points take at most six blocks with
one odd block, or at most five blocks with three odd blocks.
Fix any section of total size $k$ with all counts rounded from
half. Again assume quadraticity just on this section. Distinguish
a new point and extend antipodally to the $(k+1)$-sets on $2k+2$
points, using the original colors on sets containing the new
point after removing it. Put the new point alone in an additional
block. Fix it present and use the assumed section on the
remaining blocks. The section is quadratic and there are at most
four odd blocks, so the preceding antipodal result applies.
The [tight-path equivalence](Two-Spare-Paths.md#a-tight-path-version)
finishes the proof.
