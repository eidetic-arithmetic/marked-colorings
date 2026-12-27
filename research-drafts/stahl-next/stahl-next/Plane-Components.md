# Three linear factors in every rank

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Suppose the binary coloring of the $m$-sets of $2m$ points is
antipodal and on that layer has a formula over $\mathbb F_2$
$$
                   Q_0+L_1Q_1+L_2Q_2+L_3Q_3,
$$
where the $L_i$ are affine and the $Q_i$ have degree at most two
in the point indicators. **There is a one-change geodesic to a
complement.** There is no restriction on the linear coefficients.

If any $L_i$ has odd support, use the
[reduction to two factors](Cubic-Paths.md#three-linear-factors-on-the-whole-layer).
Otherwise label each point by its three linear coefficients.
The labels occurring with odd multiplicity form an even set with
sum zero. Two distinct labels cannot sum to zero, and neither
can six since all eight sum to zero. With at most four odd
classes the [four-point result](Matching-Sections.md#four-points-outside-the-matching)
applies by pairing within classes and leaving the odd points
outside, or by [pairing everything](Matching-Sections.md#a-cubic-test-and-parallel-classes)
if all multiplicities are even.

For the remaining case index eight odd blocks by $\mathbb F_2^3$.
We prove a section theorem with these assumptions on an antipodal
coloring.

* For every pattern of counts in the eight blocks the restriction
  is quadratic in point indicators, with the polynomial allowed
  to depend on the pattern.
* On fourteen particular sections there is **one common quadratic**.
  These sections take half of each block rounded up in the four
  blocks of an affine plane and down elsewhere, using all choices
  of the plane.

The three-factor coloring meets both conditions. The sum of the
vectors in any affine plane is zero, so on the fourteen sections
the three affine factors have the same values. The same argument
works for any number of factors when the coefficient vectors
form eight odd classes indexed by an affine three-space.

## Removing all forced changes on one row

We first give a lemma for **any number of odd blocks**. Prescribe
half the size of each rounded up or down. Assume just that on
this section the color is given by a quadratic $Q$. Choose one
representative per block and match the remaining points within
blocks. Take the representative if rounding up, omit it otherwise,
and choose a transversal of the pairs.

**Lemma.** For some such choice of representatives and matching
there is a monochromatic geodesic flipping each pair once, entirely
on the transversal cube with the representatives fixed.

Write the color on this cube as
$$
                c+b^\top z+\sum_{i<j} V_{ij}z_i z_j .
$$
In the polar graph $V$ call a component $C$ bad if all its degrees
are even and
$$
                     p_C=|E(C)|+\sum_{i\in C} b_i=1\pmod2 .
$$
This is exactly a component forcing a change by the
[order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize).
Whenever all degrees are even, $p_C$ is the color difference
under flipping the whole component, independent of the choices.

Minimize the number of bad components, then the number of
components. Suppose $C$ is bad. Choose $i=uv$ in $C$ such that
$C-i$ is connected if nonempty, and write $w$ for the
representative in the block of $u,v$. The three possible pairings
on this triple, leaving the third point as representative, have
adjacency rows toward the remaining vertices summing to zero.
Indeed the interaction of $uv$ with $xy$ is the sum of the
four pair coefficients of $Q$ across these two pairs. The graph
on the remaining vertices is unchanged. Components not touched
by the replacement keep their differences since the two choices
of pairing admit a common selected subset of the triple, of size
one or two as prescribed.

When $C-i$ is nonempty, one alternative must attach to it, by
the adjacency row sum. Choose such an alternative, or either
one if $C-i$ is empty. Say the new pair is $uw$. The new
component replaces the old bad one and any components it joins.
There is at most one bad component in their place. Thus it
cannot join any others, by the second minimization, and it
must itself be bad. Its row is exactly the old row since the
degrees of every other vertex remain even within $C$.

The third choice $vw$ therefore gives an isolated pair. Its
difference is zero. If the representative is prescribed absent,
compare the two whole-component flips starting with $u$ selected
in the triple and ending with $v,w$ respectively. Both change
color. If the representative is prescribed present, start with
$vw$ selected and end with $uw,uv$ respectively. Again both
change color. The other terminal choices are identical in the
two comparisons, proving the assertion about the isolate.
If $C-i$ is nonempty it now has an odd-degree vertex, since
every former neighbor of $i$ lost an edge. This replacement
reduces the number of bad components, a contradiction. The
order lemma proves the claim.

## An even number of changes on a second row

Return to the eight odd blocks. Choose a plane $R$ arbitrarily.
Use the lemma for that rounding pattern and retain the resulting
representatives and matching. For each plane $P$ let row $P$
mean that the representatives of $P$ are taken and the others
omitted. The transversal polynomials have the **same** polar
graph $V$ by the common quadratic, and linear coefficients $b_P$.

Write $P=P_{a,t}=\{v:a\cdot v=t\}$, where $a\ne0$ and
$t\in\mathbb F_2$. Fix $t$ at the value for $R$. For every
component the sum
$$
              p_C(P)=|E(C)|+\sum_{i\in C}(b_P)_i
$$
is affine in $a$ since the representative indicators
$1+t+a\cdot v$ are affine. Hence there is another plane $S$
with the same **total** $\sum_C p_C$ as $R$. An affine function
on $\mathbb F_2^3$ takes each attained value at least four times,
and at most one input is excluded. The two different nonzero
normals give planes meeting in two points.

Prescribe zero changes on row $R$. On row $S$ prescribe one
change in each component where $p_C(R)\ne p_C(S)$ and zero
elsewhere, choosing a single direction for each prescribed change.
The number $r$ of these directions is even. By the
[common order theorem](Common-Orders.md#the-theorem) the
prescriptions can be met from **the same starting bits**.
Indeed the targets for $Vz+L(\pi)$ on the two rows are $b_R$
and $b_S$ plus the second row's prescribed changes respectively.
The target sums agree on every component, and on components with
all degrees even the first sum is $|E(C)|$ by the lemma.

## Reversing the two paths together

Within each row the functions on separate components add, so
we can use the component orders separately. Pause each component
with a change on row $S$ just before that change. Complete the
zero-change components. With all choices except the $r$ paused
directions fixed, the transversal colors in row $S$ are now
checkerboard, since each paused flip reverses color and no two
of these directions interact.

We may choose the orientations at the pauses **independently**
while keeping a common start for the two rows. In one component
reverse both component paths, thus complementing its starting
bits in both rows. The path in $R$ is still monochromatic.
In $S$ the new pause is at the old vertex immediately after the
change. Thus just the paused bit is reversed at the pause.
This uses no complement rule within a component.

On the $r$ pairs apply the
[checkerboard step](Matching-Sections.md#the-checkerboard-step)
in row $S$. Every pattern of counts on those pairs fixes the
block counts, so all its quadratic hypotheses hold. As $r$ is
even, there is a monochromatic crossing between complementary
transversals, with nothing needed for $r=0$. Choose the reversals
just described to meet its start. After the crossing finish each
paused component by its remaining zero-change steps.

We have constructed two monochromatic geodesics from the same
transversal to its complement outside the eight representatives,
one with $R$ and one with $S$ selected throughout. They can have
different colors. Since $R,S$ meet in two indices, the
[eight-point obstruction](Eight-Point-Roots.md#a-restriction-at-one-endpoint)
gives the desired one-change geodesic.

## A tight path on odd ground

For any coloring of the $k$-sets of $2k+1$ points with the
three-factor formula, there is an ordering of $2k$ distinct
points whose $k+1$ consecutive windows of size $k$ change color
at most once. No antipodality is needed on the original ground.

Indeed add a point with indicator $y$, and put $d=1+y$. In the
formula on the original indicators $x$ substitute
$x+d\mathbf1$ for $x$ and add $d$ to the output. The substitution
is affine so it preserves the three-factor format. On a
$(k+1)$-set containing the new point this reads the original
color after removing that point. On one omitting the new point
it reads the opposite color on the complementary $k$-set of
the original ground. Apply the theorem and the
[tight-path equivalence](Two-Spare-Paths.md#a-tight-path-version).
