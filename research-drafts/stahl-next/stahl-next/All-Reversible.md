# All the edge budgets survive the reversible folds

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[One-pair construction](Reversible-Folds.md#a-single-pair) · [Adaptive path theorem](Predictable-Paths.md#the-adaptive-path-theorem)

## Averaging the earlier axes without discarding them

In the [successive reversible construction](Reversible-Folds.md#successive-folds-with-uniform-movement)
one can retain **all** pair bounds in the final output, averaged
over the processed cube. This uses a different coupling of
the clock tables. It retains uniformity, the predictable selection and the
bound by $Q(z)$ on the mean number of switches.

Specifically, let $x$ be uniform on the $r$-cube, independent
of the random map $\Pi$, and let $z$ be a fixed remaining
half. Write $A(x,z)=F(\Pi(x,z))$. Then there is a common
choice of $\Pi$ for which
$$
 \begin{aligned}
   \mathbb E D(A(x,z),A(x^j,z))&\le 1\qquad (1\le j\le r),\\
   \mathbb E D(A(x,z),A(x,w))&\le 2s+1\qquad(z,w\text{ adjacent}).
 \end{aligned}                                                    \tag{1}
$$
For an antipodal starting palette every realization still
satisfies the complement rule. At every intermediate stage
(1) holds for the directions processed so far, conditional
on **every** setting of the remaining coordinates, with
only the processed coordinates and the seed averaged.

## Translate and undo the translation

Suppose $P$ is the set of processed axes. Keep the entire
random output table $H^\omega$ still containing the unprocessed
designations, with seed $\omega$. Use the induction hypothesis
(1), allowing among the transverse edges also flips of
unprocessed pairs. The case $P=\varnothing$ is the starting
palette.

For each binary mask $c$ supported in $P$, let $T_c$ flip its
specified coordinates. Form a weighted list by including
$$
                        H^\omega(T_c x)
$$
for every seed and every mask, with product weights given by
the seed law and the uniform mask. Here $x$ includes all
coordinates. **Every** edge now obeys the appropriate bound
without averaging over $x$, because for fixed $x$ the processed
coordinates of $T_c x$ are uniform. All unprocessed point
bits are unchanged by $T_c$.

Take the next pair $i$, and use
[one reversible fold](Reversible-Folds.md#a-single-pair)
on this weighted list, removing the designations of pair $i$.
The hypotheses there hold with transverse bound $b=1$ on
each old pair direction and $b=2s+1$ on each other transverse
direction. The proof works with these different bounds since
each transverse square involves just one such direction.
Write $\Phi$ for its common random map, moving only in
direction $i$. It uses randomness independent of the actual
old seed and mask drawn as indices of the list.

If $H^\omega_*$ denotes the surviving labels, the weighted
output consists of
$$
                      H^\omega_*(T_c\Phi(x)).
$$
Use instead the random table
$$
                      H^\omega_*(T_c\Phi(T_c x)).               \tag{2}
$$
For each fixed $c,\omega,\Phi$, precomposition by $T_c$
has no effect on any distance averaged over the enlarged
processed cube $P\cup\{i\}$. Indeed it just permutes the
starting states and commutes with the coordinate and transverse edge moves. Therefore (3)
of the one-pair construction gives (1) for this enlarged
set, since averaging over bit $i$ includes both transverse
sides of each square. This proves the induction.

The two translations in (2) cancel as changes of the old
coordinates. The new operation on the input can change
only bit $i$. Since translations commute with complementation,
the error bits of the translated list are even for each
fixed index when the original palette is antipodal. The
new map and (2) thus have the required symmetry samplewise.

## The law of the motion

For the new fold the weight of error discrepancies on an
$i$-edge is independent of all coordinates of $P$, by the
uniform mask. It is also independent of the value of bit
$i$. Thus, in (2), the probability of switching depends only
on the unprocessed coordinates other than $i$, regardless
of the input mask. It is precisely (2) of the
[one-pair calculation](Reversible-Folds.md#a-single-pair).
The seed of the earlier table is independent of this decision.

Consequently applying the actual switches in reverse stage
order preserves the uniform distribution of every processed
cube, and the one-state motion has a predictable description. The mean number of switches is at
most $Q(z)$ by the same calculation using the mean mass of
the weighted errors. In particular the expected full-palette
cost of the entire motion above the moving baseline is
$O(\sqrt{Q(z)})$ by the
[adaptive path bound](Predictable-Paths.md#the-adaptive-path-theorem),
using $\Pr(I\ne\varnothing)\le\min(1,\mathbb E|I|)$ there.

One can also retain (1) simultaneously on edges involving
any two further fixed unprocessed point choices by including
those choices in the transverse graph whenever the input
edge bounds hold. The proof requires a product with the
processed pairs. It does not identify different pairings
on their common vertices.
