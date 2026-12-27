# Six odd blocks in arbitrary rank

Nick Etz and Jason Gray, with research assistance from OpenAI.

## The theorem

Partition $2m$ points into six blocks, all of odd size. Give the
$m$-sets an antipodal binary coloring. Suppose that on each count
section the color is quadratic in the point indicators. The
quadratics may be unrelated across sections.

**There is a one-change geodesic to a complement.**

For each triple $R$ of blocks take the section with half counts
rounded up on $R$ and down on the other three blocks. Choose one
representative in each block and match the remaining points
within blocks. Take the representatives in $R$ and a transversal
of the matching. Write $V_R$ for the polar matrix of the
transversal quadratic. On replacing the matching, its entries
come from the same alternating bilinear form $Q_R$ on points,
evaluated at pair vectors $e_u+e_v$.

Write $r_R$ for the maximum possible rank of $V_R$. Take two
distinct, noncomplementary triples $R,S$ with $r_R\le r_S$.
By [simultaneous selection](Common-Minors.md#an-application-to-alternating-matrices)
there is a matching attaining both maxima. Among these matchings
minimize the number of bad components for $R$, that is, the
components of $V_R$ with all degrees even on which the whole
component flip changes color.

With no bad components the [quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
gives a monochromatic transversal path in row $R$. The
[strict rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum)
contradicts $r_S\ge r_R$ under failure, since fixing the
representatives and the pair counts fixes the block counts.

## One bad component suffices

If there is a single bad component, the order lemma gives a
monochromatic path on each other component and a one-change path
on this one. On the bad component put the change last by rotating
and appending the removed prefix complemented, since flipping
the component always reverses the color. Reserve that last
pair $u,v$. Do all the other flips. By reversing and complementing
the monochromatic prefix within the bad component we can choose
either terminal point $u,v$, keeping all other terminal choices
fixed. Additivity across components gives a monochromatic prefix
in either case, of opposite colors for the two choices.

Write $A$ for the three present representatives and suppress
all points already exchanged. Take distinct $a,a'\in A$ and
an absent representative $b$. Name $u,v$ so $A+u$ has the
color of $Z=A-a+u+v$. From $A+u$ move to $Z$. If either of
$$
                  A-a+b+v,\qquad A-a-a'+b+u+v
$$
has this color, move there and finish. Otherwise both have
the color of $A+v$. Use the prefix ending at $A+v$ and
visit the two displayed sets in order. In either case we have
a monochromatic geodesic of length $m-2$, which
[suffices by antipodality](Cut-Paths.md#relation-to-instability-in-consensus).

## Replacements cannot touch a second bad component

Suppose there are at least two bad components. Take a vertex
$i=uv$ in one of them, $C$, and let $w$ be the representative
of its block. We claim that
$$
             Q_R(e_u+e_w,p)=Q_R(e_v+e_w,p)=0                  \tag{1}
$$
for every pair vector $p$ of every other bad component $F$.

The two values are equal since their sum is the old adjacency
from $i$ to $F$. If they are one, either replacement of $i$
by $uw$ or $vw$ joins the new vertex to $F$. The new component
has an odd degree at $p$ and is therefore good. Each detached
branch of $C-i$ has an odd degree too. All untouched components
retain their differences, as in the
[three-point repair](Fixed-Minors.md#repair-at-any-vertex).
Thus **both** replacements strictly reduce the number of bad
components.

Both retain rank $r_R$ since deleting $i$ alone does so. In
fact $1_C$ is in the radical and has a one at $i$, so the
other coordinate vectors still span the quotient by the radical.
At least one replacement also retains rank $r_S$. To see this,
write $M$ for the remaining matrix of $S$ after deleting $i$.
Adding a row $v$ and the corresponding column increases the
rank by two if $v\notin\operatorname{im}M$, and by zero
otherwise. This follows by eliminating the part of $v$ on a
nonsingular principal minor of full rank, using alternation.
The two new rows sum to the original row, so if the latter was
outside $\operatorname{im}M$ at least one new one is too.
This contradicts the chosen minimum and proves (1).

## Repairing down to one

We can now let the rank in $S$ decrease. Apply the
[three-point repair](Fixed-Minors.md#repair-at-any-vertex)
to any bad component. By (1) no other bad component is touched.
Hence the number of bad components drops by **exactly one**,
and the remaining bad components are unchanged.

Moreover (1) still holds among the remaining bad components.
Only one representative has changed, and the difference vector
between the old and new representatives is $e_u+e_w$ or
$e_v+e_w$. By (1) that vector is orthogonal under $Q_R$ to
every pair of every remaining bad component. Thus replacing
$w$ in (1) by the new representative preserves every required
zero, including for other pairs from this same block.

Repeat until a single bad component remains and use the
one-component argument above, which requires no rank condition.
This proves the theorem.
