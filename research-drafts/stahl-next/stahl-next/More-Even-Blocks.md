# Six odd blocks with additional even blocks

Nick Etz and Jason Gray, with research assistance from OpenAI.

## A criterion for many bad components

Use the [two-component setting](Two-Bad-Components.md#the-theorem)
with the stronger assumption that every row is quadratic on
every pattern of pair counts. Continue to assume there is no
one-change geodesic to a complement. Fix adjacent rows $R,S$
with transversal colors $f,g$ and polar matrices $V,W$.

Let $F$ be the union of the bad components of $V$, and $N$
the other vertices. Suppose the number $b$ of bad components
is positive and even. Define $T_C$ for each bad component $C$
and $G$ on $N$ as in the
[available prefixes](Two-Bad-Components.md#the-available-prefixes).
Thus $T_C$ allows us to reserve one pair in $C$ and do all
the remaining exchanges there monochromatically, ending with
either orientation of the reserved pair. At each terminal
choice in
$$
                           \prod_{C\subseteq F}T_C\times G,      \tag{1}
$$
where the product is over bad components, there is such a
prefix leaving $b$ marker pairs with all orientations free.

**If every row $g'$ adjacent to $R$ has $g'=1+f$ throughout
(1), then $\operatorname{rank} W<\operatorname{rank} V$.**

Here are the details extending the
[two-component proof](Two-Bad-Components.md#comparing-the-forms-on-the-bad-components).
The full affine span of each $T_C$ kills the cross terms of
$W$ between every two bad components. The same argument on
each $C$ shows that the edges of $W_C$ are a subset of those
of $V_C$, containing every cycle wholly or not at all. Thus
the ranks on $F$ compare as before with equality only if
$W_F=V_F$.

Use the insertion family on $N$ with directions $L$, its
annihilator $B$, and $U\subseteq L$ as in
[the full rank inequality](Two-Bad-Components.md#the-full-rank-inequality).
Exactly the same two differences in (1) give
$W_NU\subseteq B$ and $\operatorname{im} W_{NF}\subseteq B$.
Consequently the full rank cannot increase, and at equality
$W^{-1}B=U\oplus\ker V_F$, $W_F=V_F$, and $g=1+f$ on the
whole $F$ cube at each choice in $G$.

Keep one marker in each bad component. In the
[compression argument](Two-Bad-Components.md#compressing-the-two-bad-components-in-case-of-equality)
use this whole marker set as $M$. Its principal matrix in $W$
is still zero. Every radical offset $a\in\ker V_F$ still
translates the available prefixes to available prefixes with
the same markers. Thus the annihilator in (7) of that proof
still lies in $U\oplus\mathbb F_2^M$, totally isotropic for
the compressed form. The change parity is even since the
simultaneous marker flips now contribute $b$ changes in $f$
and $b$ is even. The insertion, reversal and checkerboard
argument therefore gives the monochromatic $g$ crossing on
$N\cup M$. Prepend the prefixes in all the bad components,
valid also in $g$ at the fixed choice in $G$. Its initial
point belongs to (1), so another row adjacent to both $S,R$
allows the final monochromatic exchange as in the
[two-component contradiction](Two-Bad-Components.md#the-contradiction).
This proves strictness.

## An independence property of the common matching

Suppose the point set is partitioned into six odd blocks
and any number of even blocks, and on each count section the
color is quadratic in point indicators. Take a matching within
blocks leaving one representative per odd block. Fix two
adjacent rounding triples $R,S$ among the six odd blocks,
ordered by their maximum matching ranks $r_R\le r_S$,
pairing the even blocks completely. Use a
[simultaneous maximum matching](Common-Minors.md#an-application-to-alternating-matrices)
minimizing the number of bad components in row $R$.

As in [the six odd block proof](Six-Odd-Blocks.md#replacements-cannot-touch-a-second-bad-component),
any replacement through an odd block's representative of a
pair in a bad component misses every other bad component.
Therefore we can **remove any selection of bad components
meeting odd blocks**, one at a time, losing no other bad
components. Both maximum ranks are needed only before the
first repair.

There is a further independence property. Take two pairs
$i,j$ from distinct bad components lying in the same block,
with this condition referring to the two pairs. For any
choice of endpoints $u$ of $i$, $v$ of $j$, and pair vector
$p$ in any third bad component,
$$
                         Q_R(e_u+e_v,p)=0,                    \tag{2}
$$
where $Q_R$ is the point polar form on the fixed count section.
Indeed if this value is one, all four crossed pairs are adjacent
to $p$ since the old pairs have zero adjacency to it. Either
[recrossing](Even-Block-Minors.md#repair-with-four-points)
then strictly decreases the bad count. The new pairs are
joined through $p$, giving at most one new bad component,
and detached branches of the two original bad components
have an odd degree.

Both recrossings preserve rank in $R$ as the two old pairs
can be deleted with no rank loss, by the two independent
component indicators in the radical. At least one preserves
rank in $S$. Take a nonsingular principal submatrix of full
rank in $S$. If it uses neither pair this is immediate. If
it uses just one pair, the old pair vector is the sum of two
crossed vectors, one from each recrossing. If it uses both
pairs, use the [four-point alternating identity](Common-Minors.md#the-simultaneous-selection-theorem).
In both cases multilinearity of the Pfaffian gives the
assertion. This contradicts minimality and proves (2).
The assertion for untouched bad components persists after
the odd-block repairs, since their pairs and the point polar
form have not changed.

## Removing two markers without restricting the others

In the checkerboard left by the available prefixes, any two
markers $i,j$ from the same block can be exchanged together
while leaving **all other marker orientations free**.
The intermediate state fills $i$ and empties $j$.
Use the same point quadratic since this keeps block counts
unchanged. The color difference on entering that state from
a fixed orientation of $i,j$ is independent of every other
marker bit, by (2). Thus we can choose the diagonal fitting
the mixed color, and it works simultaneously at all choices
of the other bits. The other end of the diagonal has the
same color by the checkerboard rule. Repeating this operation
on disjoint pairs preserves free orientation of all the
unused markers.

## Six odd blocks and one even block

**An antipodal coloring quadratic on each count section
of six odd blocks and one even block has a one-change
geodesic in every rank.**

Use the common matching above. With no bad components the
[original rank comparison](Rank-Contact.md#six-outside-points-force-a-strict-rank-maximum)
proves the theorem. Of the bad components let $k$ be the
number supported entirely on the even block.

If $k$ is odd, repair all the others through odd blocks,
then remove markers in pairs within the even block, leaving
one free marker. If $k$ is even and there is any other bad
component, repair all but one of the others and remove all
$k$ markers in pairs. In both cases
[one free marker suffices](Six-Odd-Blocks.md#one-bad-component-suffices).

It remains that all $b=k>0$ bad components are supported
on the even block and their number is even. At any choice
of one marker per bad component, with all other terminal bits
of an available prefix fixed, select any two markers. Remove
all the others in pairs. The [four-corner constraint](Two-Bad-Components.md#a-four-corner-constraint)
now gives $g'=1+f$ on a square varying the selected two bits,
for every adjacent row $g'$. Thus every mixed second
difference of $g'+f$ on the original marker cube vanishes,
since the function is quadratic and each pair of bits had
such a square. The sum is affine, and constant on a square
for every pair of directions, so is identically one.

This gives the condition on all of (1). The strict rank
comparison contradicts $r_R\le r_S$, proving the theorem.
