# Six outside points and a checkerboard remainder

Nick Etz and Jason Gray, with research assistance from OpenAI.

## The local statement

Suppose a monochromatic prefix leaves three present points $R$,
three absent points $B$, and $r$ unexchanged pairs. Assume any
transversal $x$ of these pairs can be the terminal choice of
such a prefix, with everything else there unchanged, and that
the terminal color is checkerboard
$$
                          \chi(x)=c+\sum_i x_i .
$$
The prefix may depend on $x$, including its color. Only the
remaining points will be used in the following exchanges.

Fixing any choice of outside points and pattern of pair counts,
assume the colors are quadratic in the remaining singleton
choices. **If $r=1,3,5$, the prefix can be continued in one
color through $r+1$ more exchanges.** On an antipodal middle
layer the resulting length is $m-2$, which
[suffices](Cut-Paths.md#relation-to-instability-in-consensus)
for a one-change path to a complement.

More generally the same holds for odd $r$ if each of the
$2r$ checkerboard sections fixing one singleton with $R$
present has a proportion **greater than $1/4$** of transversals
admitting monochromatic geodesics to their complements on the
remaining $r-1$ pairs. For $r=3,5$ this follows from the
[small matching counts](Matching-Paths.md#three-conclusions),
since on an even checkerboard a path with at most one change
between opposite transversals must be monochromatic.

## One free pair

With one remaining pair $u,v$ no polynomial hypothesis is
needed. Take distinct $a,a'\in R$ and $b\in B$. Name the two
points so that $R+u$ has the color of $Z=R-a+u+v$. From $R+u$
move to $Z$. If either of
$$
                  R-a+b+v,\qquad R-a-a'+b+u+v
$$
has this color, move there and finish. Otherwise both have
the color of $R+v$. From that start visit the two displayed
sets in order. This argument uses just two present anchors
and one absent anchor.

## A constraint from every anchor swap

Assume now $r\ge3$ is odd and the asserted continuation fails.
Fix $a\in R,b\in B$ and write $g$ for the coloring after the
swap $a\to b$, on the remaining pairs with $R-a+b$ present.
Its transversal colors must be antipodal. Otherwise the
[matching theorem](Matching-Sections.md#the-theorem) gives a
monochromatic crossing there. One of its two endpoint
transversals has the crossing color in row $R$, since $\chi$
changes between them. Start at that endpoint in $R$, make the
swap and follow the crossing.

Fix a pair $i$. Let $S_s$ consist of the successful starts
on the remaining pairs in row $R$ with choice $s$ on $i$,
for $s=0,1$. Success means a monochromatic geodesic on those
$r-1$ pairs to the complementary transversal, allowing mixed
pairs. Both sets are nonempty by the matching theorem. They
are disjoint, since a common start would allow either
orientation of $i$ after the crossing, by traversing the two
paths backwards, and the one-free-pair result would finish.

For every $y\in S_0\cup S_1$ one has
$$
                           g(0,y)+g(1,y)=1.                    \tag{1}
$$
Indeed otherwise $g$ takes one value at both choices over $y$
and the opposite value at both choices over $\bar y$, by
antipodality on its transversals. For the successful fixed
choice $s$ the crossing in row $R$ has the same color at
$y,\bar y$. End at whichever makes the swap color-preserving,
then flip $i$ in $g$, giving the required two extra steps.

The left side of (1) is affine in $y$. If $S_0,S_1$ together
have size greater than $2^{r-2}$, it is identically one.
Under the stated density hypothesis this holds for every $i$,
so $g=\chi$ or $g=1+\chi$ on the transversals.

## Finishing in either checkerboard row

If $g=\chi$, first make the color-preserving swap $a\to b$.
Choose $a'\in R-a$ and a pair $i$. Consider the section with
$a'$ dropped and $i$ full in this new row. If it admits equally
colored complementary transversals, the matching theorem gives
a monochromatic crossing of the remaining $r-1$ pairs. Choose
the initial point on $i$ to fit its color on filling $i$ and
dropping $a'$, then follow it. If instead all the complementary
transversals are opposite, fix a singleton of $i$ and keep
$a'$ present. The remaining checkerboard is even and has a
monochromatic crossing. Orient this crossing to end where
dropping $a'$ and filling $i$ preserves color. Both constructions
give $r$ steps after the first swap.

If $g=1+\chi$, consider the section obtained from the original
row $R$ by dropping $a$ and filling $i$. In case of a
monochromatic crossing there on the $r-1$ pairs, choose the
initial singleton on $i$ to enter with the crossing color.
After the crossing drop the original point of $i$ for $b$.
We finish in row $g$ at the complement of our initial
transversal, so this last step too preserves color. Otherwise
this mixed section has opposite colors at complementary
transversals, by the matching theorem. Use a monochromatic
crossing in row $R$ with one singleton of $i$ fixed, ending
where dropping $a$ and filling $i$ preserves color. Again
finish by dropping the original point of $i$ for $b$.
This proves the local statement.

In particular, without any density hypothesis and for arbitrary
odd $r$, failure requires each neighboring row $g$ to be
antipodal and to have a **nonzero** polar matrix. For each
nonzero row $i$ of such a matrix, the disjoint $S_0,S_1$ must
fit in the same affine hyperplane (1).

## Obtaining the free pairs

For a row $R$ on an arbitrary matching with six points outside,
assume its transversal coloring is quadratic. Let $r$ count
the bad components in its polar graph, namely those with all
degrees even and complement difference one. By the
[order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize),
take zero changes in all other components and one change in
each bad component. On each bad component rotate the path to
put its change last and reserve that last pair. This is
possible since the component color changes under complementation.
By [reversing and complementing the prefix](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality)
its terminal orientation on the reserved pair can be chosen
freely, keeping the other terminal bits fixed. Additivity gives
exactly the required checkerboard on these $r$ pairs. The local
hypotheses on pair counts follow, for example, if each of the
twenty rows and the sections with two outside points are
quadratic on every pattern of pair counts.
