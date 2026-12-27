# Prescribed polar minors with even blocks

Nick Etz and Jason Gray, with research assistance from OpenAI.

## Repair with four points

Prescribe half counts, rounded up or down on odd blocks, in a
collection of blocks of arbitrary sizes. Assume the coloring on
this section is quadratic in point indicators. Pair within the
blocks, leaving one representative per odd block as in the
[odd repair](Fixed-Minors.md#repair-at-any-vertex).
Call a component of the transversal polar graph bad when it
has all degrees even and flipping all its pairs changes color.

**If two different bad components contain respective vertices
$uv,wz$ from the same block, one of the two alternative pairings
of those four points strictly decreases the number of bad
components.** The four points can be in any block.

Delete the two vertices of the graph. Every branch of either
of their old components now has an odd degree at each former
neighbor of the deleted vertex. On every untouched component
the difference under its whole flip is unchanged, since the
two pairings admit a common transversal and all other pairs
are unchanged. The graph outside the two moving vertices is
also unchanged.

Suppose both alternative pairings fail to improve. In each
replacement both new vertices must then lie in different bad
components. Any untouched outside component of the original
graph has identical adjacency to both new vertices, since
the two new adjacency rows sum to the sum of the old ones.
Thus neither new vertex touches such a component. Each branch
attaches to exactly one of the new vertices. On a branch,
the adjacency vector of the attaching vertex is exactly the
nonzero vector of the degree parities in that branch.

Consider the three bad whole-component flips involving the
pairs $uv,uw,vw$ in their respective matchings. Their adjacency
rows towards the unchanged pairs sum to zero by the quadratic
formula. Therefore each branch belongs to zero or two of
these flips. The flips give a triangle of choices with $z$
always selected. Start at $uz$ on the four points and with
any transversal on the unchanged pairs. The first flip on
$uv$ takes us to $vz$, the one on $vw$ to $wz$, and the one
on $uw$ back to $uz$. Each edge uses two valid transversals
of its own matching and all other choices return because
each branch was flipped evenly. Three color changes around a
triangle are impossible.

## A bound preserving an arbitrary minor

Fix a partial matching whose polar matrix is nonsingular.
Complete it arbitrarily and minimize the number of bad
components over all completions retaining it. Every bad
component contains an unprescribed pair since its indicator
would otherwise be a null vector of the minor. By the
[three-point repair](Fixed-Minors.md#repair-at-any-vertex)
none of its unprescribed pairs can be in an odd block.
By the four-point repair no two bad components can have
unprescribed pairs in the same even block. Thus
$$
       \#\{\text{bad components}\}
       \ \le\ \#\{\text{even blocks with unprescribed pairs}\}.
$$

In particular take an antipodal coloring with **six odd
blocks and any number of even blocks**, quadratic on every
count section. Choose a rounding $R$ up on three of the odd
blocks and down on the other three. Let $r_R$ be its maximum
matching rank, and $S$ any different, noncomplementary
rounding. Suppose there is a matching of size $r_R$ with
nonsingular polar matrices on both $R,S$, **leaving
unprescribed pairs in at most one even block**.

Then there is a one-change geodesic to a complement. Indeed
keep this matching and use the bound for $R$. With a single
bad component the [one-free-pair argument](Six-With-Markers.md#one-free-pair)
applies after the [component prefixes](Six-With-Markers.md#obtaining-the-free-pairs).
With none the [strict rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum)
applies, since $S$ has rank at least $r_R$ on this completion.

As a consequence all the
[profile exclusions](Common-Minors.md#six-odd-blocks)
extend to one additional even block, using profiles that count
it too. More generally they hold for each profile with all
but at most one even block fully paired in the prescribed
minor, by the same simultaneous selection argument.
