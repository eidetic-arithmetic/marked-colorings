# A path on one matching with quadratic sections

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Fix **one** perfect matching of the $2m$ points. Color all $m$-sets
by a binary function $h$. On each matching pair an $m$-set takes
zero, one or two points. For every fixed pattern of these counts,
assume the coloring has degree at most two over $\mathbb F_2$
in the choices made on the pairs with count one. The polynomials
for different patterns may be unrelated.

**For each parity $p$ attained by $h(X)+h(X^c)$ on transversals,
some transversal admits a shortest path to its complement with
exactly $p$ changes.** Here a transversal takes one point of
each matching pair. The path can leave the transversals.

In particular this gives a one-change geodesic in the antipodal
case. It also gives a tight path with at most one change for
a coloring on $2k+1$ points satisfying the matching hypothesis
after omitting just one point. Write the departures and then
the arrivals in the order of the exchanges to obtain the windows.

We use induction on $m$. Fixing any pairs to have both or neither
point, in equal numbers, and fixing any other pairs to prescribed
singletons leaves the hypothesis on the remaining pairs. In dimension
zero only parity zero occurs and the empty path works.

## The checkerboard step

Assume first that on the transversals the colors are checkerboard,
so flipping any one pair reverses the color. The required parity
is $m\bmod 2$. One direction is immediate, so let $m\ge2$.

Select two pairs $i,j$. Consider the smaller coloring on the other
$m-2$ pairs obtained by taking **both** points of $i$ and **neither**
of $j$. Call this the mixed section. Any geodesic between
complementary transversals in this section lifts to a geodesic
between complementary transversals of the original matching.
Begin by dropping the selected point of $j$ and filling $i$.
At the end drop the original point of $i$ and fill $j$ with its
other point. The two initial choices on $i,j$ let us set the
initial color freely.

* If $m$ is odd, apply induction to the mixed section for either
  parity that occurs. If the resulting path has one change, start
  with its first color and end with its last color. If it has no
  changes, start with its color and make the only change at the end.
* If $m$ is even and the mixed section has any same-color
  complementary transversals, apply induction to get a
  monochromatic path in it, and again start in its color.

In the remaining case $m$ is even and **all complementary
transversals of the mixed section have opposite colors**. Fix the
choices on $i,j$ to singletons instead. The resulting coloring
is checkerboard on its transversals with an even number of pairs.
By induction there is a monochromatic path there from $y$ to
$\bar y$ on the other pairs. Exactly one of $y,\bar y$ has the
path color in the mixed section. At that end append or prepend
the two exchanges through the mixed section, flipping both $i,j$.
The new end still has the path color by the checkerboard rule.
This proves the step.

## Reducing to the checkerboard step

For general quadratic colors on the transversals use the
[order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize).
The interaction graph has one vertex per pair and an edge for each
quadratic term. The coloring is a sum of functions of the separate
components. In each component with all degrees even, its complement
difference is a constant, and a geodesic realizes just that many
changes, zero or one. In the remaining components either choice is
possible. Thus choose one change on precisely the components of
constant difference one, adding a single component of variable
difference if needed to obtain total parity $p$. Such a component
exists if needed since $p$ occurs.

In each component of constant difference one, rotate its path to
put its change last, appending the removed prefix complemented.
Stop just before this last exchange. Either choice on the reserved
pair can be obtained with every other terminal choice in that
component fixed, by [reversing and complementing the monochromatic
prefix](Mixed-Diagonals.md#a-reduction-to-diagonals-without-antipodality).
If there is a component of variable difference with one change,
pause its path just before that change, this time keeping the
orientation of the paused pair fixed. Complete all zero-change
components. All exchanges so far have preserved color.

With the other choices held fixed, the reserved and paused pairs
have checkerboard colors by additivity across components. Their
number has parity $p$. Use the checkerboard step, or induction if
the dimension has decreased, to obtain a crossing with exactly $p$
changes. Reverse this path if necessary to respect the one fixed
orientation. Choose the prefixes on the other components to
arrive at its initial transversal. After the crossing finish the
paused component if present. These last exchanges preserve color
by additivity. All points have been used once, proving the theorem.

## A cubic test and parallel classes

For a coloring of degree at most three in the point indicators
it is enough to test **just the transversal cube of one matching**
for quadraticity. Indeed the coefficient of three choice bits is
the sum of the cubic coefficients over the eight triples taking
one point from each of the three pairs. It is independent of the
counts and choices in every other pair. Thus vanishing on that
cube implies vanishing on all sections of this matching.

For example, suppose on each section defined by counts in a
partition into even blocks, the coloring is quadratic in the point
indicators. Pair within blocks. Every count pattern of the matching
lies in one section of the partition, so the theorem applies
without any bound on the number of blocks. This allows
$$
               Q_0+\sum_{a=1}^{d} L_a Q_a
$$
for arbitrary $d$, affine $L_a$ and quadratic $Q_a$, whenever
each vector of coefficients of the $L_a$ occurs on an even number
of points. Pair points of equal vector.

## Four points outside the matching

Let $m\ge2$ and leave four points outside a matching of $m-2$
pairs. Suppose $h$ is antipodal. For each count pattern on the
pairs and each fixed choice among the four points, assume $h$
is quadratic in the remaining singleton choices.

**There is a one-change geodesic to a complement.** In fact,
choose any two of the four points to be present initially, say
$a,b$. It is enough to have quadraticity just when the selected
outside points are $a,b$ or $b$.

We construct a monochromatic geodesic of length $m-2$, which
[suffices by antipodality](Cut-Paths.md#relation-to-instability-in-consensus).
With $a,b$ present, the theorem above already gives it if some
complementary transversals of the matching have equal colors.
Otherwise the transversal coloring with $a,b$ present is antipodal.
Use the [reduction above](#reducing-to-the-checkerboard-step) to
make a monochromatic prefix leaving an odd number $r$ of pairs
with checkerboard colors and freely choosable terminal orientations.
There is no paused component of variable difference.

Pick one remaining pair $i$. Fix the already exchanged points
at their terminal choices, retain $b$, omit $a$ and take both
points of $i$. This leaves $r-1$ pairs to which the theorem
applies with this new choice of fixed points.

* If there are equally colored complementary transversals, use
  their parity to find a monochromatic crossing on the $r-1$
  pairs. Start it by dropping $a$ and filling $i$, choosing
  the point initially taken from $i$ to give the color of the
  crossing. This is possible by the checkerboard rule.
* Otherwise choose a singleton on $i$ and keep $a,b$ present.
  The $r-1$ pairs have checkerboard colors on the transversals
  and $r-1$ is even. Thus there is a monochromatic crossing
  between complementary transversals. In the section with $a$
  dropped and $i$ full, the colors at these two ends differ.
  Orient the crossing to finish at the end where dropping $a$
  and filling $i$ preserves color. Make that exchange last.

In either case arrange the prefix to end at the required
orientation of all $r$ pairs. These last $r$ exchanges preserve
color and no point is used twice. This proves the assertion.

Consequently for a cubic antipodal coloring it suffices that
on **one matching cube** every cubic term meet a specified
set of at most two directions. Leave the points of those
directions outside the matching, adding another direction if
needed. The same independence of third differences as above
gives the required quadraticity. In the linear-factor example
this allows up to four coefficient vectors with odd multiplicity,
with no bound on the total number of vectors.
