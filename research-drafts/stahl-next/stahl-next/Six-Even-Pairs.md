# Six additional pairs beside six odd blocks

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Statement

Take six odd blocks and any number of even blocks having at
most twelve points **in the even blocks altogether**. An
antipodal coloring quadratic in point indicators on each
count section has a one-change geodesic to a complement.

The key to treating six independent even pairs is to look
for any interaction involving them, across all matchings and
all rounding rows. A surviving interaction can be kept in
the simultaneous maximum of two polar ranks. If none survives,
the checkerboard comparison becomes affine.

## The affine comparison

Use a monochromatic prefix leaving a free checkerboard
$\chi$ of $b$ markers beside three present and three absent
anchors, as in [the local statement](Six-With-Markers.md#the-local-statement).
Assume quadraticity on all pair-count sections for each fixed
choice of anchors. Assume failure of the one-change conclusion.
For a row obtained by one exchange of anchors write $g$ for
its marker colors.

If $g$ is affine, **$g=1+\chi$ and $b$ must be even**.
For odd $b$ this is the
[odd-marker proof](Six-With-Markers.md#a-constraint-from-every-anchor-swap),
including its one-free-pair argument, since it rules out
each affine neighbor separately.

Suppose $b$ even and $g$ agrees with $\chi$ somewhere. Fix
the choices at that point on the bits absent from $g$.
Then $g=\chi$ for every choice of the other bits. Make the
anchor exchange and flip all the absent bits, preserving
color. The remaining bits are free and have checkerboard
colors in $g$. If their number is even, cross them all
monochromatically by the
[matching theorem](Matching-Sections.md#the-theorem).
If odd, use one further present anchor to get the same
number of monochromatic steps. Namely, drop this anchor
and fill a remaining pair. If the resulting section admits
a monochromatic crossing of the other pairs, choose the
initial singleton of this pair to enter with its color.
Otherwise the complementary transversal colors in this
section are opposite by the matching theorem. First cross
the other pairs with the anchor and a fixed singleton still
present, orienting this even checkerboard crossing so that
dropping the anchor and filling the pair works at the end.
In each case there are $b+1$ further exchanges in one color,
a contradiction.

## A nonzero interaction can be retained

Round half counts up on three odd blocks $R$ and down on the
other three. Let $r_R$ be the maximum rank of the polar graph
of transversal colors over within-block matchings with one
representative left out of each odd block. These ranks and
graphs agree at complementary triples by antipodality.

Suppose some matching for $R$ has a polar edge incident to
a pair of an even block. There is a maximum-rank matching for
$R$ with such an edge. Indeed apply
[simultaneous selection](Common-Minors.md#the-simultaneous-selection-theorem)
to the Pfaffian witnessing the maximum rank and the bilinear
form witnessing the edge, with their respective profiles.
In this maximum-rank graph choose a nonsingular principal
minor of full rank using a vertex from an even block. This
is possible since a coordinate vector with a nonzero column
is nonzero modulo the radical, hence extends to a coordinate
basis there.

Now take any other noncomplementary rounding $S$ with
$r_S\ge r_R$, complementing $S$ if necessary to make it
adjacent. By simultaneous selection with the profile of the
specified full-rank minor in $R$ and any full-rank minor
profile for $S$, the common maximum ranks can be attained
while keeping an edge in $R$ incident to an even-block pair.
Minimize the number of bad components of $R$ under these
joint conditions.

The [independence of odd-block replacements](Six-Odd-Blocks.md#replacements-cannot-touch-a-second-bad-component)
still holds. Indeed removing any odd-block pivot of a bad
component cannot remove all edges at even-block vertices.
Such a vertex adjacent to that pivot has even degree and
therefore at least one other neighbor. The minimum thus
rules out a replacement touching a second bad component
as before. In particular we may subsequently remove any
selection of bad components meeting odd blocks, one by one,
without disturbing the remaining bad components.

At this original minimum at most five bad components are
supported entirely on even blocks. Otherwise all six available
vertices there would be isolated bad components, contrary to
the retained edge.

## Counting the bad components

Write $k$ for the number of bad components supported entirely
on even blocks at a joint minimum with the independence property.
If $k\le5$, we always have a contradiction.

* For odd $k$, remove all other bad components, then use the
  [odd-marker theorem](Six-With-Markers.md#the-local-statement).
* For even $k\le4$ with another bad component present, retain
  just one of the others, giving the same contradiction.
* With no other bad component, $k=0$ contradicts the
  [rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum).
  For $k=2,4$ the
  [four-corner](Two-Bad-Components.md#a-four-corner-constraint)
  or [four-marker](Four-Free-Markers.md#a-local-constraint)
  constraint applies to every choice of component prefixes.
  Thus the [many-component comparison](More-Even-Blocks.md#a-criterion-for-many-bad-components)
  contradicts $r_R\le r_S$.

This proves that any row admitting an interaction incident to
an even-block pair must have strictly larger maximum rank than
every different noncomplementary row. In particular, among the
ten complementary pairs of rounding triples, at most one has
such an interaction **on any matching**.

## When interactions are absent

Take two of the other nine or more complementary pairs and
orient their representatives as adjacent triples $R,S$ with
$r_R\le r_S$. Choose a common maximum matching minimizing
the number of bad components of $R$. The odd-block independence
again holds. We are left with $k=6$, so all six even-block
pairs are isolated bad components of $R$.

If there is any other bad component, remove all but one of
the others by odd-block repairs. This leaves seven free
markers, six on the even blocks. The neighbor $S$ is affine
on them, since any possible interaction would involve an
even-block pair. This contradicts the affine comparison above.

Finally suppose just the six bad components are present.
The affine comparison gives $g'=1+f$ on every checkerboard
packet, in the notation of the
[many-component comparison](More-Even-Blocks.md#a-criterion-for-many-bad-components),
for every neighbor of $R$ other than the possible exceptional
complementary pair. This suffices for the same comparison.
Indeed the proof uses this equality for $S$ until its last
step, where it needs one more such row adjacent to both
$R$ and $S$. There are four choices, obtained by keeping
the departure or the arrival of the exchange and changing
the other point. At most one is exceptional, since no two
of these neighbors of $R$ complement one another. The strict
rank inequality again contradicts $r_R\le r_S$, proving
the result.
