# Moving the owner errors to other labels

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A criterion in terms of uncancelled changes

Let $N=2ms+\Delta$ binary labels on the middle slice of $2m$
points be opposite at complements, with Hamming distance at most
$2s+1$ on each Johnson edge. Fix **any** $2t$ points, $t=o(m)$,
called paid. Write $n=m-t$. On the $2n$ remaining points, called
free, designate $s$ labels per point with disjoint lists and
compare them to signed point indicators. There is **no accuracy
hypothesis**. Let $e(X)$ be the joint binary vector of errors.
Write $F$ for the remaining $2ts+\Delta$ labels.

Fix a paid half $\alpha$ and use $z$ for a free half. In
expressions on this slice we abbreviate $\alpha\cup z$ by $z$,
writing $-z$ for the complementary free half with $\alpha$ still
fixed. Choose maps
$$
      W_z:\{0,1\}^{2ns}\longrightarrow\{0,1\}^{|F|}
$$
that are contractions for Hamming distance, with $W_z=W_{-z}$.
They may depend on $\alpha$. Work with the corrected vector
$$
                    A(z)=F(z)\oplus W_z(e(z)),                 \tag{1}
$$
where $\oplus$ denotes addition modulo two in each coordinate.
For instance one fixed map can send each error bit to one
chosen output or discard it, taking the parity at every output.

Call a free exchange $zy$ good if both conditions hold.

* No designated error at either moving point changes.
* The two rules $W_z,W_y$ agree on **both** $e(z)$ and $e(y)$.

Call all other exchanges bad. At a uniform free transversal $z$
of a uniform matching, put
$$
        B(z)=\sum_{i\ {\rm bad}}
           \min\big(D_A(z,z^i),\lceil\sqrt n\rceil\big),        \tag{2}
$$
where $z^i$ flips matched pair $i$. An uncorrected error may
be frequent and change on many exchanges. It is the **remaining
movement of $A$** on these edges that costs in (2).

Suppose the choices above, with fixed paid ground and with rules
allowed to vary with the paid half, give
$b=\mathbb E_{\alpha,z,\text{matching}}B(z)$. Put
$$
           r=\frac{\sqrt{t+1}+b}{\sqrt n}.
$$
Then
$$
             \Delta_+\ll \sqrt n\, r^{1/3}\log^4 n .           \tag{3}
$$
In particular if $t=O(m^{1-\delta})$ and $b=O(m^{1/2-\delta})$
for some fixed $\delta>0$, this gives a power saving over $\sqrt m$.
One can minimize $b$ over the rules. Even with $W_z=0$,
(3) only charges changes of $F$ on bad edges.

The logarithmic factors in (3) are useful when $r$ is polynomially
small. For the unconditional logarithmic improvement use the
[one-third range](Complemented-Slots.md#result), which has much
smaller logarithmic losses under its choice of accurate owners.

## Why complementation survives the correction

Put $X=\alpha\cup z$, $Y=(-\alpha)\cup z$ where $-\alpha$ is the
other paid half. On these two vertices every free point is fixed,
so the distance of the designated labels equals $D_e(X,Y)$.
Let $g$ be the minimum number of parity changes of the full
palette along a shortest paid path from $X$ to $Y$. Thus
$D(X,Y)\le 2ts+g$, and by the
[paid path estimate](Paid-Slices.md#only-the-endpoint-errors-enter)
we have $\mathbb E_{\alpha,z}g=O(\sqrt t)$, including $g=0$
if $t=0$. Since $F$ is opposite and $e$ unchanged at full
complements,
$$
 \begin{aligned}
   D_F(X,Y^c)&=|F|-D_F(X,Y)
                \ge \Delta-g+D_e(X,Y),\\
   D_A(z,-z)&\ge D_F(X,Y^c)-D_e(X,Y^c)\ge\Delta-g.             \tag{4}
 \end{aligned}
$$
For the second line use the common contraction at $z,-z$.
In particular moving an arbitrarily large number of errors in
(1) incurs **no additional loss** in the endpoint bound.

Select a paid half with $\mathbb E B\le 3b$ and
$\mathbb E_z g=O(\sqrt t)$ by Markov. The expectations below
are for this fixed half. The labels and rules only need to
meet the stated conditions on this slice for the free argument.

## Good directions and the alternating exceptions

On a good exchange the raw vector $(F,e)$ changes in at most
one coordinate. Indeed the designated labels at the moving
points use $2s$ changes. On the others their changes equal the
changes of their errors. By the agreement of the rules and
contraction, $A$ also changes by at most one bit. For a fixed
starting vertex, the changed bit of $A$, or absence of any
change, is determined by the raw change alone. In particular,
on two consecutive good steps that reverse the same raw change,
the corrected pattern returns to its starting value. Use the
common rule at the intermediate vertex for both steps.

Let $k_c$ count good directions at $z$ changing output $c$ and
$K_0=\sum_c\sqrt{k_c}$. With exception of probability
$\exp(-\Omega(\sqrt n))$,
$$
                            K_0\ll\sqrt n.                      \tag{5}
$$
Indeed apply the [exchange array estimates](Free-Squares.md#good-and-bad-edges)
to the raw changes of $F$ and the hidden changes of $e$.
They use no bound on the amount of error, and restricting to
a subset of the old good exchanges can only decrease their
raw counts. Combining raw types into one output type can only
decrease the sum of square roots. We use the same bound on the
sum over the raw types themselves. All these counts are
polynomially bounded on the exceptional event.

A square with all four steps good and changing $A$ in two
alternating bits has four raw changes alternating between two
distinct raw types. In fact the four raw single changes close
up, and immediate reversals have just been excluded. At least
one of these raw types is an error owned by a point of the
**other** moving pair. Otherwise the designated errors at the
four points of both pairs are constant throughout. Keep only
the designations at these four points, counting all remaining
labels as additional labels. The two alternating raw changes
are now alternating changes of these additional labels, since
each external owner's membership is constant on the square.
The [extra Johnson neighbor argument](Free-Squares.md#the-squares-with-nonzero-circulation)
excludes this. Indeed both exchanges from that neighbor to
opposite corners use only these four points, so the full
$2s$ baseline and the same two opposite-pair inequalities
hold with these designations.

Consequently if each output is sampled with probability at
most $p$ and distinct pairs at most $p^2$, the conditional
mean Euclidean norm of the indicators of such alternating
squares with both changes sampled is
$$
                            O(p^2\sqrt n)                       \tag{6}
$$
off the same exception. At a corner group by the hidden raw
type that is owned by the other pair. Its owner specifies
that other direction uniquely. Its own output and the output
on that fixed direction are fixed and distinct. Thus its
contribution is at most $p^2$ times the square root of its
raw multiplicity, which sums as claimed. In particular the same
grouping bounds the sum of square roots of alternating-square
multiplicities by output pair, since each group uses a single
pair and merging groups only decreases that sum. This estimate also
applies to alternating **slots** when each sampled output is
assigned one slot. Alternating slot changes on four good
steps force alternating output bits by closure.

## A criterion directly on the corrected patterns

One can improve (3) by declaring exchanges good directly from
$A$, **without** requiring either of the two original conditions
on good exchanges. It suffices that the following estimates hold.

1. A good exchange changes $A$ in at most one bit.
2. The sum of square roots of good output multiplicities satisfies
   (5), with a uniform constant.
3. At a matching vertex let $k_{cd}^{\rm alt}$ count squares of
   four good steps alternating in distinct bits $c,d$, with each
   pair unordered. Put
   $$
                    Z=\sum_{\{c,d\}}\sqrt{k_{cd}^{\rm alt}}.
   $$

Use these good and bad edges in (2) and put
$$
    b=\mathbb E_{\alpha,z,\text{matching}}(B+Z/\sqrt n).
$$
With this definition (3) holds as well. Indeed the left side
of (6) is at most $p^2 Z$ by grouping the squares by the two
required output bits. Thus we will only need its first moment
bound $O(\Lambda^2r)$, with $\Lambda=p\sqrt n$. Choose the paid
half in (4) to bound the conditional mean of $B+Z/\sqrt n$ by
three times its mean. The preceding proof under the original
conditions gave $Z=O(\sqrt n)$ off the exponential exception,
so this generalization includes (3) as stated. We assume (5)
uniformly for each fixed paid half in this version.

## A first moment estimate without a cutoff

We prove (3) in the range
$$
 L=\log n,\qquad n^{-1/2}\le r,\qquad
        \epsilon=r^{1/3}L^4\le 1/2 .
$$
Otherwise the [square root bound](Sphere-Coupling.md#the-square-root-range)
suffices for (3). Assume $\Delta\ge2\epsilon\sqrt n$.
Use the [slot preallocation](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
with
$$
      K=\lceil 2\log_2 n\rceil,\qquad
      p=\frac{K\log L}{\epsilon\sqrt n},\qquad
      \Lambda=p\sqrt n=O(r^{-1/3}L^{-3}\log L).
$$
Each output independently receives a uniform slot, then is
sampled independently with probability $p$. Take the parities
in each slot. Fix the allocation until reaching the final
collision count. Samples in disjoint slot groups are independent.
We have $p\lceil\sqrt n\rceil\ge1$ and $p=o(1)$.

Use the [mixed norms](Anchored-Products.md#parameters-and-estimates)
$N_q(U)=\|\mathbb E_H |U|_2\|_{L^q}$, averaging the independent
sample $H$ before taking the outer norm over matching and
corner. As there, we may include a common independent uniform
base corner $o$ of the same matching cube in the outer norm.
Consider a bounded antisymmetric reading $a$ of absolute value
at most one on steps of a sublist of the parity slots. Write
$J$ for the indicators of nonconstant steps on that sublist.
The good part has conditional mean Euclidean norm
$O(\Lambda)$ by (5) off its exception. The bad part satisfies
$$
          N_1(J_{\rm bad})\ll\Lambda r,\qquad
          N_2(J_{\rm bad})\ll\sqrt{\Lambda r},                  \tag{7}
$$
by counting bad activations and Jensen, since the conditional
mean count is at most $pB$ by clipping.

The circulation $da$ has an assignment $C$ with
$$
                    N_1(C)\ll\Lambda^2 r .                      \tag{8}
$$
As in [the raw assignment](Free-Squares.md#the-squares-with-nonzero-circulation),
charge adjacent active bad edges at their common corner. Otherwise
charge an active bad edge and an adjacent good step with a distinct
sampled change there. These cost $O(pB+p^2BK_0)$ in conditional
mean norm. Clipping is valid also for the latter bound, since
one clips only when the single good witness bound $p$ already
suffices. With no active bad step, a nonzero circulation
requires four alternating steps, covered by (6). In all cases
the assigned corner has both incident steps active. Since
$p^2\sqrt n=\Lambda^2/\sqrt n\le\Lambda^2r$, this proves (8).
We do not require a small second norm of these assignments.

For the potential use **only the good part** $a_g$ of $a$.
With $D_i$ the half difference at flip $i$ and
$\mathcal L=\sum_iD_i$, put
$$
    P_0=-\tfrac12\mathcal L^{-1}\sum_iD_i(a_g)_i,\qquad
    P(x)=P_0(x)-P_0(o),\qquad R=\delta P-a,
$$
using inverse zero on constants and forward increments $\delta$.
Then with $h=\lceil L\rceil$,
$$
 \begin{split}
 N_h(P)&\ll\Lambda L^{3/2},\\
 N_1(R)&\ll\Lambda^2rL,\qquad N_2(R)\ll\Lambda L.               \tag{9}
 \end{split}
$$
The first bound follows from the
[large moment estimate](Anchored-Products.md#an-anchored-potential)
applied to $a_g$ using (5). For the residual, first take the
potential of the full reading. The noise integral in
[the mixed lift](Mixed-Lift.md#the-potential-and-its-integer-values)
split at $1-n^{-8}$ has first norm bounded by
$O(L N_1(C)+n^{-4}n)$, using the trivial $O(n)$ natural
circulation norm in its final interval.

For either $q=1,2$ the operator sending an edge array $v$ to
the gradient of its potential has $N_q$ norm $O(L)$. Indeed
its entries are sums over $i$ with operators
$D_jD_i\mathcal L^{-1}$. Apply the conditional Bessel estimate
twice at noise correlation $\sqrt u$ in the integral over
$0<u<1-n^{-8}$, as for the assigned norm in the mixed lift.
This costs $O(L)$. In the final interval the noise operator
is contractive, and each $D_i$ is bounded by averaging the
two translations with opposite signs. Even summing the
bounds separately for all $n^2$ entries costs $O(n^{-6})$.
This proves the operator bound and justifies removing the
bad input at first norm cost $O(\Lambda r L)$ by (7).
Applying the operator bound to $a_g$ also gives the second
residual bound in (9).

## Mixed products and comparison

For an independent reading $b_1$ on disjoint slots, on either
sheet, form
$$
        w(x,y)=\tfrac12(P(x)+P(y))\,b_1(x,y).
$$
In the [mixed area formula](Mixed-Lift.md#a-mixed-area-formula)
the combined assignment cost for $dw-\mathcal A(a,b_1)$ and
the first norm of $2w_i-2P(x)(b_1)_i-a_i(b_1)_i$ is
$$
        O\big(\Lambda^3 r L^{3/2}+
                          \Lambda^{3/2}\sqrt r\, L\big).         \tag{10}
$$
In fact at a common corner the mean product of $|R|_2$ with
the activation norm of the independent reading is bounded by
$$
        O\big(\Lambda N_1(R)+\sqrt{\Lambda r}\,N_2(R)\big)
$$
by (5),(7), conditional independence and Cauchy–Schwarz.
The exponentially small exceptions are negligible using the
second norm. This suffices for the edge product and the
replacement of $\delta P$ by $a$ in the area by assigning
adjacent products to their common corner.

The remaining term is $\bar P\,db_1$ with $\bar P$ the mean
over the square. The term with $P$ at the assigned corner costs
$O(\Lambda^3 rL^{3/2})$ by Hölder, (8) and (9). Indeed the
assigned norm has $N_{h/(h-1)}=O(\Lambda^2r)$ by interpolating
(8) with the trivial $O(n)$ bound, since $r\ge n^{-1/2}$.
For the difference from $\bar P$ use
[the two paths from the assigned corner](Anchored-Products.md#paying-for-the-far-corner).
The constant term costs (8). Each incident residual multiplies
a bounded assignment with both incident edges active, so can
be paid against the activation of the **other** incident edge.
For the far residual use the minimum of the two far residuals
against each of the four readings, choosing the adjacent
residual each time. All products are covered by the common
corner estimate. This proves (10).

Use [the centered expansion](Centered-Comparison.md#sampling-and-centering)
with total absolute coefficient at most $4K^3$. The total
cost from (10) tends to zero, since
$$
       K^3\Lambda^{3/2}\sqrt r\,L
               =O(L^{-1/2}(\log L)^{3/2})=o(1)
$$
and the other term is smaller. We detail the phase estimate
since the slots are preassigned. As in
[simultaneous control of the phases](Centered-Comparison.md#simultaneous-control-of-the-phases),
use the same anchor $o$ throughout. The maximum phase distance
$Z_j$ there for abstract elementary steps of slot $j$ uses only
the other slots and has mean at most
$$
                 C\sqrt K\,(K^3\Lambda^2rL+\Lambda r).
$$
This is the maximum inequality (5) there applied to the phase
increments, using $N_1(R)$ in (9) and the first bound of (7)
for non-elementary steps. Every good step moves at most one
slot, and there are no repeated samples. Upon substituting
the other pattern's actual steps, good activations of slot
$j$ cost at most $pK_0=O(\Lambda)$ in conditional mean norm,
independently of those phases for fixed allocation. Thus pay
$O(\Lambda)$ times the last display for **each** $j$, allowing
a negligible exception by boundedness of $Z_j$. Their sum
is $o(1)$ since
$$
            K^{9/2}\Lambda^3 r L
               \ll L^{-7/2}(\log L)^3 .
$$
Use (7) for the bounded residue error on active bad steps.

Now apply [the final winding bound](Centered-Comparison.md#the-final-winding-bound).
The raw $\Gamma$ terms with bad changes cost
$O((1+K^3)\Lambda^2r)=o(1)$ by
[the three assignments](Power-Log-Range.md#contributions-involving-bad-edges),
using (5) on either sheet and the clipped counts in (2).
On squares with only good active steps we must additionally
allow alternating squares. These have bounded elementary
$\Gamma$ and cost $O(p^2\sqrt n)=o(1)$ by (6) on each sheet
in the original case, or cost
$O(\Lambda^2r)=o(1)$ by the bound on $Z$ in the generalized case.
All remaining terms require a near-collision of the two
patterns at $x,-x$ by the same cancellation on two trees.

Finally average over the allocation. By (4) and Markov,
$\Pr(D_A(x,-x)<\epsilon\sqrt n)=O(r/\epsilon)$.
The [Fourier count for the slots](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
gives probability $O(K^4 2^{-K})$ of at most four slot
differences at all other vertices, even after prescribing two
witnesses. It applies since $K=O(L)$ and
$\exp(-2p(\epsilon\sqrt n-2)/K)=O(L^{-2})$.
The remaining cost is therefore at most
$$
         O\big(\Lambda^2(r/\epsilon+K^4 2^{-K})\big)+o(1)=o(1).
$$
The test function has mean squared modulus $1-o(1)$ by the
same count. This contradicts the winding inequality and proves
(3).

## The switching example after correction

Use the [palette with switching owners](Switching-Owners.md#construction).
At output $g_r$ take the parity of the errors at all $f_{jr}$,
and discard every other error. Here $r$ indexes a stage group
in the construction. In signs the corrected $g_r$ equals

* its original paid point sign before the three stages of $r$,
* a possibly moving sign during its two intermediate stages,
* the branch sign $\sigma$ after the third stage.

Indeed in the last case the raw bit has sign
$\epsilon_{i(j,r)}$ and the error sign is
$\sigma\epsilon_{i(j,r)}$. If no branch is active all correction
bits are zero. The extra sign $\operatorname{sgn}U_0$ stays as
in the construction.

In the criterion directly on $A$ **all directions can be
declared good, and $Z=0$**. To see this, across one exchange
the height changes by at most one. If it changes at a switch
of branches, it can only move between zero and one. During
a single group of three stages only the output of that group
can vary. At the common height $3r$ between two successive
groups the entire corrected list of the $g$ labels is fixed
by $r$ and the branch sign. Thus at a vertex, at most two
successive outputs can be changed on its incident edges,
in addition to the extra sign. This implies (5). The extra
sign changes only on edges with both heights zero. Thus every
edge changes at most one output.

If a square has some positive height, there $|U_0|\ge 8$,
and in fact $|U_0|\ge9$ by oddness. The extra sign is constant
throughout that square, since two steps change the score by
at most eight. The range of heights has length at most two.
If two different branches have positive height on the square,
their lead must reverse by at least sixteen, possible in two
steps only at gaps both equal to eight. Every positive height
on that square is then one, so only $g_1$ can change.
Otherwise the branch at positive heights is fixed and so is
its sign. To change two different outputs the square must then
have minimum height $3r-1$ and maximum height $3r+1$ for some
$r$. These are opposite corners, with both others at height
$3r$, where their patterns agree. This excludes alternation.
At height zero alone just the extra sign can change. This
proves the claim.

Thus (1) removes even the square obstruction of order
$\Lambda^2/\sqrt{\log n}$ from that example. One must use
the direct criterion here. An exchange which both moves a
completed owner and crosses a new stage can still be bad under
the original definition and move a different corrected output.
