# Extending a prescribed nonsingular set of pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Repair at any vertex

Take a collection of disjoint odd blocks of points. In each
block prescribe half its size rounded up or down. Suppose the
color on this section is a quadratic in point indicators.
Keep one representative per block, present if rounding up and
absent if rounding down, and pair the rest within blocks. On
the transversal cube the color has the form
$$
            c+b^\top x+\sum_{i<j}V_{ij}x_i x_j.
$$
Call a component $C$ of the polar graph $V$ bad if all its
degrees are even and flipping the whole component changes color.
Such a flip has constant difference, since $V1_C=0$.

**A bad component can be repaired at any one of its vertices.**
More precisely, for any $i=uv$ of this component, let $w$ be
the representative of its block. Replacing the pair by $uw$
or $vw$ and using the third point as representative strictly
reduces the number of bad components for at least one choice.
This strengthens the
[odd-block repair](Plane-Components.md#removing-all-forced-changes-on-one-row)
by allowing cut vertices.

Indeed the three possible adjacency rows towards all the other
pairs sum to zero, by summing the point coefficients across each
two pairs. The graph on those other pairs is unchanged. Each
branch of $C-i$ is a component with an odd degree, since every
branch has a former neighbor of $i$. Every old component outside
$C$ untouched by the replacement keeps its flip difference,
as the old and new choices on the triple have a common selected
set. Only the new component of the replacement pair can be a
new bad component.

Suppose neither change improves the count. Both replacement
components are then bad. Each must include whole components of
the graph with $i$ deleted. On any such component the new
adjacency row is either zero if detached, or exactly its vector
of degree parities if attached, by evenness of the new degrees.
Consequently each branch of $C-i$ attaches in exactly one of
the replacements, and each outside component attaches in both
or in neither, by the row sum.

Start the two new whole-component flips with identical choices
on all other pairs. On the triple start with $w$ alone if
rounding down, or with $u,v$ if rounding up. This is a common
start for the two new matchings. Both flips change color, so
their ends have equal colors. But the two ends are valid choices
for the original matching, differing by exactly its whole
component $C$. They differ on $uv$, on all the branches and
nowhere else. This contradicts badness of $C$ and proves the
claim.

## Keeping a principal minor

Prescribe any partial matching within the odd blocks. Assume
the polar matrix on just these pairs is nonsingular. This
matrix is independent of how the matching is completed because
the same quadratic holds throughout the section.

**The partial matching extends to a choice of representatives
and pairs admitting a monochromatic path flipping every pair
once, with the representatives fixed.**

Complete arbitrarily. A bad component cannot be entirely among
the prescribed vertices since its indicator would give a nonzero
null vector of the prescribed matrix. Repair at any of its
unprescribed vertices and repeat. At termination no bad
components remain, so the
[order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
gives the path. One can in particular retain the largest
possible polar rank over all choices of the matching. Indeed a
symmetric matrix has a nonsingular principal submatrix of its
rank, as is seen by choosing coordinate vectors forming a
basis modulo its radical.

## A test with six odd blocks

Suppose an antipodal coloring on the $m$-sets of $2m$ points
is quadratic on each count section of six odd blocks. For each
triple $R$ of blocks take the half counts rounded up on $R$
and down elsewhere. Let $r_R$ be the largest polar rank of a
matching within these blocks for that rounding.

**A one-change geodesic exists** if there are two distinct
noncomplementary triples $R,S$ and a partial matching of size
$r_R$ within the blocks whose polar matrices for **both**
roundings are nonsingular.

Extend the matching by the preceding result for $R$. The
resulting six representatives are the outside points in the
[strict rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum).
All the count sections needed there are quadratic because
fixing the pair counts fixes the block counts. The full polar
rank for $R$ is $r_R$, and that for $S$ is at least $r_R$ by
the prescribed minor. This contradicts the strict inequality
required under failure.
