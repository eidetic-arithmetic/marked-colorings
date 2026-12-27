# Four even blocks beside six odd blocks

Nick Etz and Jason Gray, with research assistance from OpenAI.

## The theorem

**An antipodal binary coloring quadratic in point indicators
on each count section of six odd blocks and at most four
even blocks has a one-change geodesic to a complement.**

Use the [proof through three even blocks](Four-Free-Markers.md#six-odd-blocks-and-up-to-three-even-blocks).
The argument eliminating odd cases still works. Indeed after
the odd-block repairs and the removal of marker pairs within
each even block, at most five markers remain, and the
[odd-marker argument](Six-With-Markers.md#the-local-statement)
covers odd sizes through five.

Thus we have a positive even number of bad components, all
supported on even blocks. Again retain any two of their markers,
pairing off all the others within each block as far as
possible. The cases of two or four remaining markers have
already been proved. For six remaining markers, the four
not singled out lie in four distinct even blocks. Thus the
block sizes among these six markers are either $3,1,1,1$ or
$2,2,1,1$.

## Two repeated pairs or one triple

Call the six marker colors in row $R$ the checkerboard $\chi$.
Let $g$ be the color on these markers after one specified
exchange of anchors from $R$. The error
$$
                             p=g+\chi+1
$$
is quadratic in the six bits. We prove it vanishes everywhere
under failure of the theorem.

Every two markers $i,j$ in the same block have a
[diagonal independent of all the other bits](More-Even-Blocks.md#removing-two-markers-without-restricting-the-others).
Thus for some $t_{ij}$ we can make their two exchanges
monochromatically and finish with either choice satisfying
$x_i+x_j=t_{ij}$, leaving the other four orientations free.
By the [four-marker constraint](Four-Free-Markers.md#a-local-constraint),
$p$ vanishes on this hyperplane.

For sizes $2,2,1,1$, a nonzero $p$ could therefore only be
the indicator of the simultaneous pair equations
$x_i+x_j=1+t_{ij}$ on both repeated blocks. Indeed using the
two left sides plus $t_{ij}$ as coordinates, each monomial
must contain both coordinates and the degree is at most two.

In this case choose the first four bits to satisfy these
two equations and start with the specified anchor exchange.
This preserves color since $p=1$. Flip both pairs in the
first repeated block in succession, then both pairs of the
second. At each flip $p$ changes, so $g$ stays constant.
The last two bits are still freely orientable and have
checkerboard colors. Use a mixed diagonal to flip them both
monochromatically. These seven exchanges would give the
required length $m-2$.

For sizes $3,1,1,1$, $p$ can only be nonzero where the three
equations $x_i+x_j=1+t_{ij}$ hold simultaneously on the first
three markers. If consistent, their solutions there are two
complementary triples, say $000,111$ after renaming the ends
of the pairs. The second difference on the first two bits
is constant by degree. According to the third bit it equals
$p$ at $000$ or at $111$, with the other three bits arbitrary.
Thus if $p$ is nonzero, it is one precisely when the first
three bits agree.

Write $y$ for the last four bits, including the third bit
$s$. Start with the first two bits $s,s$, and make the
anchor exchange, preserving color. Flip one of the first two
bits to arrive at $1,0$. This preserves color since $p$
changes. All $y$ are free at this stage and have checkerboard
colors in the new row. Use the
[matching theorem](Matching-Sections.md#the-theorem) to choose
a monochromatic crossing on these four pairs, from $y$ to
$\bar y$. Flip the remaining one of the first two bits.
The first three now agree again, so the last flip also
preserves color. This too gives seven exchanges.

Consequently $p$ must vanish in both cases. The same
quadratic interpolation on the original marker cube as in
the [three-even-block proof](Four-Free-Markers.md#six-odd-blocks-and-up-to-three-even-blocks)
now gives the strict rank inequality contradicting the common
maximum ranks.
