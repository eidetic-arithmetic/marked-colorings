# Repeated moving errors on parallel edges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A necessary obstruction to the two-thirds range

Start with $N=2ms+\Delta$ binary labels on the middle layer
of $2m$ points, opposite at complements and at edge Hamming
distance at most $2s+1$, where $s$ is a nonnegative integer and
$\Delta\ge0$. Take any of the
[adaptive restrictions](Adaptive-Slices.md#result) there, with
$\delta=1/4$, remaining dimension $n\sim m$, designated errors
$e$ and further list $F$. Use a uniform matching on the free
ground and a uniform transversal $x$. Put
$$
       \rho=(\log n)^{-1/2},\qquad l=\log(1/\rho).
$$
A direction is bad when some error at one of its moving points
changes. For a bad direction $i$ write $L_i(x)$ for the nonempty
set of these moving error changes. For every direction $i$ let
$D_i^F(x)$ be the set of changes of $F$, with size $d_i(x)$.
A good direction changes at most one label of $F$.

For distinct labels $c,d$ of $F$ let $m_{cd}(x)$ count ordered
pairs of distinct directions $i,j$ at $x$ satisfying all of the
following.

* The direction $i$ is bad and changes $c$.
* The direction $j$ is good and changes $d$.
* The parallel step $j$ at $x^i$ is good. The parallel step $i$
  at $x^j$ is bad, and
  $L_i(x)\cap L_i(x^j)\ne\varnothing$.

Thus a particular moving error must change **on both parallel
edges**. Write
$$
   Z(x)=\sum_{c\ne d}\sqrt{m_{cd}(x)},\qquad
   r=\rho^2+\frac{\mathbb E Z}{n}.
$$
Then
$$
              \Delta\ll\sqrt n\, r^{1/3}l^4 .                    \tag{1}
$$
In particular, if $\mathbb E Z=O(n/\log n)$, this gives
$\Delta\ll\sqrt n(\log\log n)^4/(\log n)^{1/3}$.
The corresponding marked price deduction uses **every fixed
exponent below $2/3$** in the logarithmic factor of the
quadratic range, under this condition on the adaptive slice
of a putative saving, by
[the same argument](Power-Log-Range.md#the-bound).
The condition is open for slices arising from sufficiently
large excess. The earlier
[unconditional exponent](Complemented-Slots.md#result) is $1/3$.

For example a sufficient condition is
$$
    \mathbb E\sum_c \sqrt{\#\{i\text{ bad}: c\in D_i^F(x)\}}
                            =O(\sqrt n/\log n).                 \tag{2}
$$
Indeed $Z$ is at most this sum at $x$ times the sum $K_0$
of the square roots of the good label multiplicities. The
[exchange array estimate](Free-Squares.md#good-and-bad-edges)
gives $K_0=O(\sqrt n)$ except with probability
$\exp(-\Omega(\sqrt n))$. The bad multiplicity sum is at most
$B=\sum_{i\text{ bad}}d_i$, with
$\|B\|_2=O(\rho\sqrt n)$ by (3) of the adaptive restriction.
Use $K_0\le n$ and Cauchy–Schwarz on the exception.
In particular $\rho^2\le r\ll\rho$ always.

## Which sampled squares can contribute?

Sample each label of $F$ independently with probability
$p=\Lambda/\sqrt n$ and assign each sampled label one parity
slot. The allocation can be fixed arbitrarily before sampling.
We use $1\le\Lambda\le\rho^{-1}$. On any sublist project the
patterns to these parity bits. A step is active when its
projected pattern changes. We claim an assignment of the
indicator that a projected square does **not** trace a tree,
with conditional mean norm over the sample satisfying
$$
        N_1\ll\Lambda^2 r,\qquad N_2\ll\Lambda^2\rho .          \tag{3}
$$
Here $N_q$ takes the Euclidean norm over assigned direction pairs,
then the sample mean, then the $q$th norm over matching and
corner, as in [the product proof](Anchored-Products.md#parameters-and-estimates).
A walk traces a tree when its nonconstant steps are edges of a
tree on its visited patterns. The assignment charges a corner
with both incident steps active.

If a closed walk of length four does not trace a tree, then
after stationary steps are removed it is a triangle or a
simple quadrilateral. In particular adjacent active steps admit
distinct slot witnesses, hence distinct sampled raw labels.
There must be an active bad step. Otherwise four alternating
good changes would give a raw alternating square, excluded by
[the additional Johnson neighbor](Free-Squares.md#the-squares-with-nonzero-circulation).
When adjacent bad steps are both active, assign there. Otherwise
choose an active bad step $i$ and an adjacent active good step
$j$, and assign at their common vertex $x$.
As in [the basic assignment](Free-Squares.md#the-squares-with-nonzero-circulation),
the conditional mean norm is bounded by $C(pB+p^2 BK_0)$.
Use the trivial bound $O(n)$ for the norm of the indicator
array on the exponential exception in the bound on $K_0$.
This proves the second norm estimate in (3). For the first
norm we refine these same assignments. Set
$$
        T_*=\sum_{i\ {\rm bad}} |L_i(x)|.
$$
By the [incoming count](Adaptive-Slices.md#the-second-moment-on-moving-directions)
$T_*\le U+B_{\rm in}$, where $U=|e|$, so
$\|T_*\|_2\ll\rho\sqrt n$.

For adjacent active bad edges use distinct witnesses and count
squares directly. The cost is at most $C p^2\mathbb E B^2$.
For a bad-good assignment, if $j$ at $x^i$ is bad, direct
counting costs at most $C p^2\mathbb E B T_*$. Indeed the
sampling probability is at most $p^2 d_i(x)$ by the distinct
witnesses on $i,j$. In the sum over corners and directions
change the vertex to $x^i$, where $i$ is still bad with
$d_i$ unchanged, and the number of bad $j$ is at most $T_*$.
Both bounds are $O(\Lambda^2\rho^2)$. This exchange of corners
is only in an expected count.

Suppose now $j$ is good at both ends of the bad step.
The errors are unchanged along $j$ at $x$ since $F$ changes
there. At $x^i$ at most one hidden error can change along $j$.
Thus the moving error changes of the two parallel $i$ edges
differ by at most one member. If both are bad they have a
common member. These squares are counted in $m_{cd}(x)$
for some distinct sampled witnesses $c,d$, at total cost
at most $p^2\mathbb E Z$ by grouping by the witnesses.

There remains a good $i$ at $x^j$. Thus $|L_i(x)|=1$ and
$j$ at $x^i$ changes the corresponding hidden error, with
no change of $F$. Put $d$ for the sole change of $F$ on $j$
at $x$. Since $i$ at $x^j$ changes at most one label of $F$,
closure gives $|D_i^F(x)\mathbin{\triangle}\{d\}|\le1$.
We need a distinct sampled witness $c$ on the bad step, so
$D_i^F(x)=\{c,d\}$.

For clarity we can charge this last case by counting even when
the hidden multiplicities are large. At $v=x^i$ group by the
changed hidden error along $j$. Its owner specifies $i$, so
the required two witnesses on that edge are fixed. Each
group of $k$ such directions at $v$ costs at most $p^2\sqrt k$.
For the original assignment at $x$, each such group goes
entirely to the single vertex $v^i$ with the same direction
indices. Thus the triangle inequality after grouping and summing
over $v$ gives cost $O(p^2\sqrt n)$ by
[the hidden multiplicity estimate](Free-Squares.md#good-and-bad-edges).
This does not change the assignment used for the second norm.
Since $1/\sqrt n\le\rho^2$, the proof of (3) is complete.

## Sharper mixed estimates

Use the [centered comparison and anchored products](Centered-Comparison.md)
with
$$
 \epsilon=r^{1/3}l^4,\qquad K=\lceil 40l\rceil,\qquad
 p=\frac{K\log l}{\epsilon\sqrt n},\qquad
 \Lambda=p\sqrt n=O(r^{-1/3}l^{-3}\log l).
$$
Assume $\Delta\ge2\epsilon\sqrt n$. Fix the
[uniformly random slot allocation](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
until the collision count. As in that proof, all estimates are
uniform for any finite $F$.

We record the new rates to check the dependence on $r$.
Use the [large-list cutoff](Power-Log-Range.md#uniform-estimates-for-large-lists)
$\lambda=\min(1,\sqrt n/U)$, applied at the smaller endpoint,
with the notation there. We have
$$
   \Pr(\lambda<1)+\Pr(G\ne0)+\mathbb E V^2=O(\rho^2).            \tag{4}
$$
Indeed $G$ is the norm of the cutoff decreases, so a decrease
requires $U>\sqrt n/2$ or $T_*\ge(\sqrt n/2-1)/2$ by
[the cutoff calculation](Free-Squares.md#cutting-off-the-edge-field).
Both counts have second norm $O(\rho\sqrt n)$. The truncated
incoming and outgoing counts in the numerator of $V$ are
bounded by the untruncated counts with the same estimates.

Take any antisymmetric reading $a$ of absolute value at most one
on steps from a sublist. Write $a'$ for its cutoff. The bad
activation indicators have both $N_1,N_2$ at most $O(\Lambda\rho)$
by bounding the conditional mean norm by $p B$. Thus
$N_2(a-a')\ll\Lambda\rho$. For its first norm, on good active
edges use the conditional mean bound $pK_0$ times the indicator
$\lambda<1$, since the errors are unchanged. For bad edges,
the cutoff can have an effect only at $U>\sqrt n/2$ or
$T_*\ge(\sqrt n/2-1)/2$ at the starting corner. Use the same
probability bound from (4) and Cauchy–Schwarz against $pB$.
Hence $N_1(a-a')\ll\Lambda\rho^2$.

For the two assignments to the circulation of $a'$ in
[(1) of the anchored calculation](Anchored-Products.md#parameters-and-estimates)
we now have
$$
 \begin{array}{c|cc}
         &N_1&N_2\\ \hline
   C^{(0)}& O(\Lambda^2r)&O(\Lambda^2\rho)\\
   C^{(1)}& O(\Lambda\rho^2)&O(\Lambda\rho).
 \end{array}                                                     \tag{5}
$$
Indeed the first is (3) multiplied by the minimum cutoff on
the square and a bounded circulation. The second has conditional
bound $O(\Lambda(1+V)\mathbf1_{G\ne0})$ as there. Use (4).
The natural corner bound $O(\Lambda^2)$ in both norms is
unchanged, since the older inputs with $O(\rho)$ in place
of $O(\rho^2)$ remain valid.

For the potential $P$ with common anchor, decompose linearly
into the good and bad parts as in
[the anchored potential](Anchored-Products.md#an-anchored-potential).
The estimates become
$$
  \begin{split}
   N_{\lceil l\rceil}(P_g)&\ll\Lambda l^{3/2},
       \qquad N_2(P_b)\ll\Lambda\rho,\\
   N_1(\delta P-a)&\ll\Lambda^2r l,
       \qquad N_2(\delta P-a)\ll\Lambda^2\rho l .
  \end{split}                                                    \tag{6}
$$
Use the same noise integral split, now at $1-\rho^4$, using
(5) times $O(l)$ on the first interval and the natural bound
times $O(\rho^2)$ on the last. The potential bounds use the
good conditional bound and the new bad second norm.

In particular [both mixed products](Anchored-Products.md#paying-for-the-far-corner)
cost $O(\Lambda^3 r l^{3/2})$ in first norm. To verify the rate,
the good potential multiplies the first norm in (5) up to
$O(l^{3/2}\Lambda)$ by Hölder and interpolation as there, since
the ratio of the displayed norms is at most $1/\rho$.
The bad potential multiplies their second norms by $O(\Lambda\rho)$.
A residual times an activation costs at most its first norm
times $O(\Lambda)$ on good edges and its second norm times
$O(\Lambda\rho)$ on bad edges. The residual times $C^{(1)}$
is paid at second norms. All other products in that proof are
no larger, using that both incident steps in $C^{(0)}$ are active.

## Comparison on short steps of arbitrary shape

The original absolute bound for the contribution of bad steps
to the raw circulation $\Gamma$ is too costly at these parameters.
We extend the [centered expansion](Centered-Comparison.md#sampling-and-centering)
to arbitrary steps in a way that permits tree cancellation far
from the diagonal. Keep the binary comparison $T$ and the
symmetric reading $R$ given by (6) in
[the integer comparison](Mixed-Winding.md#an-integer-comparison-of-two-patterns).
Write $\mathcal K(e,f)$ for the mixed difference of $T$ on
steps $e=(A,A')$, $f=(B,B')$ to distinguish it from the
number of slots.

For each step $e$, use both paths that change its differing
slots once each, one in increasing and one in decreasing order.
Let $e_i$ be its elementary substep at slot $i$, using a
constant step if necessary. For each pair of steps take the
mean over the two independent path choices and set
$$
                U(e,f)=\mathbb E_{\rm paths}
                              \sum_{i<j}\mathcal K(e_i,f_j).    \tag{7}
$$
Thus on elementary steps we have exactly the old rule.

This has a centered expansion in independent readings of
absolute coefficient sum at most $4K^3$ as before. Indeed
expand the factors
$1-A_u-B_u=((1-2A_u)+(1-2B_u))/2$ in each summand of $T$.
For a particular product, each elementary difference on one
side now takes the difference of its distinguished factor
and evaluates all others on that side at the intermediate
pattern of its path. Take the mean of increasing and decreasing
orders on that side. This uses only its own slots, since the
values on those slots at step $i$ depend only on their order
relative to $i$. The reading is antisymmetric because reversing
the step interchanges the two orders. Divide the distinguished
differences by two for unit bounds, compensating by a factor
four in the coefficients. This proves the expansion and the
same bound by counting terminal and differentiated slots.

Whenever **every** intermediate pattern of the first step
is distinct from **every** intermediate pattern of the second
for these paths, we have
$$
                       U(e,f)-U(f,e)=\mathcal K(e,f).           \tag{8}
$$
Indeed for the elementary substeps the mixed differences
reverse sign under interchange by the complement identity for
$T$, and vanish on equal slot indices. Hence their full double
sum gives (8) by telescoping. The circulation cancellation
on [two disjoint trees](Mixed-Winding.md#cancellation-on-a-product-of-trees)
now holds for trees of arbitrary steps whenever this intermediate
disjointness holds for every pair of their edges. That proof
uses just (8) on each rectangle and the zero circulation of
each reading on its own tree.

We also need the following property for any closed four-step
walk of pairs. If $\Gamma\ne0$, there are two consecutive steps
with distinct slot changes, **one on the first pattern and one
on the second**. The area terms have this property because a
contributing product uses distinct slots on different patterns
on consecutive edges. For the sum of $R$ terms, expand $T$ as
a sum of products $u(A)v(B)$ on disjoint slot sets. A contribution
of the first variable to $R$ is
$\delta u(A)\operatorname{mid}(v(B))$, and for the swapped
pattern the analogous product holds. The sum around the walk
equals the area of the two increment lists up to sign by
[the mixed area identity](Mixed-Lift.md#a-mixed-area-formula),
since increments have zero circulation. Every nonzero term
again gives the required adjacent changes.

Use [the centered field and common anchor](Centered-Comparison.md#simultaneous-control-of-the-phases)
with (7). The total cost of the mixed errors between its
circulation and $\Gamma$ is $O(K^3\Lambda^3r l^{3/2})=o(1)$
by (5),(6). In the edge congruence the maximum phase error
for abstract elementary second steps at slot $j$ is independent
of the sampling in that slot. Indeed every contributing
first reading omits $j$. In the maximum phase estimate we bound the non-elementary
steps separately. Such a step has two distinct sampled raw
changes on a bad edge.
Its activation norm in first moment is at most the expected
count, bounded by
$$
              p^2\mathbb E\sum_{i\text{ bad}} d_i^2
                    \le p^2\mathbb E B^2\ll\Lambda^2\rho^2 .
$$
Thus by the proof of (6) of the centered comparison with the
rates (6) here, the maximum phase error for slot $j$ has mean
$O(\sqrt K(K^3\Lambda^2r l+\Lambda^2\rho^2))$. The elementary
formulas have not changed. For fixed allocation, the actual
good activations in one slot have conditional mean norm
$O(\Lambda)$ off the exponential exception. Summing the product
with this bound over all $j$, as in
[the preassigned phase estimate](Correcting-Owners.md#mixed-products-and-comparison),
costs $O(K^{9/2}\Lambda^3r l+K^{3/2}\Lambda^3\rho^2)=o(1)$ by
the definition of $\Lambda$. On edges with projected bad
changes the bounded phase residue costs $O(\Lambda\rho)=o(1)$.

## Long steps and the final count

The raw circulation satisfies $|\Gamma|\ll1+K^3$ by (7)
and the coefficient sum. If either pattern fails to trace
a tree, assign by (3) at cost $O((1+K^3)\Lambda^2r)=o(1)$.
Call a step long if it changes more than $K/32$ slots on
one pattern. We next show that all squares containing a long
step also have negligible cost.

A long change is on a bad edge. If an adjacent side has a
bad activation on either pattern, assign there by counting
active bad sides. Before the raw circulation factor this has
first norm $O(\Lambda\rho)$, since the square root of the
number of pairs is at most the number of incident bad
activations. Otherwise, for nonzero $\Gamma$ some neighboring
side must have a change, necessarily good. Indeed if both
neighbors are stationary the two opposite steps cancel.
The good witness is one sampled label. On the long step
choose a distinct sampled label, possible since there are
many differing slots.

Set $T_0=\epsilon\sqrt n/l^3$. For the long step at direction
$i$ with $d_i>T_0$, the probability bound for the two witnesses
is $p^2$ per pair. For $d_i\le T_0$, even after prescribing
both witnesses there must be at least $K/32-2$ additional
sampled labels among at most $T_0$ labels. The binomial
tail bound, since $pT_0=K\log l/l^3$, gives an extra factor
$\exp(-\Omega(K\log l))$. The [grouped neighboring-side count](Power-Log-Range.md#contributions-involving-bad-edges)
therefore bounds the mean cost before the size factor by
$$
 C p^2\sqrt n
 \left(\mathbb E\sum_{i\text{ bad}} d_i\mathbf1_{d_i>T_0}
          +e^{-\Omega(K\log l)}\mathbb E B\right)
$$
up to exponentially small exceptions. This applies on both
patterns, allowing the good witness on either one. By the
edge inequality, on bad edges
$d_i\le2|L_i|\le2(u_i(x)+u_i(x^i))$, where $u_i$ counts errors
at the two owners of pair $i$. Hence
$$
   \mathbb E\sum_{i\text{ bad}}d_i^4
                          \lesssim \mathbb E U_{\rm err}^4
                          \lesssim (\rho\sqrt n)^4
$$
by [the moment bound](Adaptive-Slices.md#result), writing
$U_{\rm err}=|e|$. Thus the last cost after the size factor
is at most
$$
    O\left((1+K^3)\Lambda^2\rho
       \big((\rho l^3/\epsilon)^3+e^{-\Omega(K\log l)}\big)\right)
       =o(1)
$$
since $r\ge\rho^2$. This finishes the long steps.

On the remaining squares both walks trace trees and every
step changes at most $K/32$ slots. A closed four-step tree
walk uses at most two distinct tree edges. Hence all vertices
and all intermediate patterns for (7) are within $2K/32$
slots of the pattern at **any** given corner, on their
respective sheets. If $\Gamma\ne0$ the two patterns at that
corner differ in at most $K/8$ slots by (8) and tree
cancellation. Use the two adjacent witnesses proved after
(8). If one is a projected bad change, its cost now needs
a little care since we have not ruled out a single bad step.
For two bad changes the expected count bound $O(p^2\mathbb E B_*^2)$
suffices, where $B_*$ adds the two bad counts. For a bad and
a good change, group by the good label and sum over the bad
witnesses at that same corner. For two good changes use the
usual grouping by both labels.

In detail, average now over the slot allocation. Write
$$
   J(x)=\mathbf1_{\{D_F(x,-x)<\epsilon\sqrt n\}}+C2^{-K/3}.
$$
Even after prescribing two witnesses the probability of at
most $K/8$ differing slots is bounded by $J(x)$ by the
[preallocation Fourier estimate](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling).
Indeed $K=O(l)$ and $e^{-2p(\epsilon\sqrt n-2)/K}=O(l^{-2})$,
so each point mass at a far pair is $O(2^{-K})$, and the
ball of radius $K/8$ has size at most $2^{2K/3}$ by the
binary entropy bound. By (1) of
[the adaptive restriction](Adaptive-Slices.md#result),
$\mathbb E J\ll m^{-1/16}/\epsilon+2^{-K/3}$, allowing slack.
Each specified pair now costs at most $p^2 J(x)$ in the
grouping. Using the good bound on both sheets, the total
cost for these squares is therefore at most
$$
 C'(1+K^3)\Lambda^2
       \big(\rho^2+\rho\sqrt{\mathbb E J}+\mathbb E J\big)+o(1)
                     =o(1)
$$
by Cauchy–Schwarz and $\|B_*\|_2\ll\rho\sqrt n$.
The elementary edge errors on good steps need at most two
differing slots as in the centered comparison, and similarly
cost $O(\Lambda\mathbb E J)+o(1)$. The mean squared modulus
of the odd test function tends to one by the same separation
estimate. The [winding inequality](Mixed-Winding.md#a-test-allowing-zeros)
gives the required contradiction.

## What the switching example forces

The condition cannot be deduced from the moment and endpoint
estimates alone. On the free slice in
[the switching example](Switching-Owners.md#two-transverse-changes)
a positive fraction of matching corners have $\gg\rho\sqrt n$
bad directions changing pairwise distinct labels $g_v$, and
$\gg n$ transverse good directions changing one further label
$g_r$. Each such pair is counted above. Indeed the moving
owner $i(j,v)$ has its error status change on both parallel
edges, and both scoring steps are good. Thus there
$\mathbb E Z\gg\rho n$. The designated errors are even under
free complementation, $U=O(\rho\sqrt n)$ pointwise, the extra
sign gives separation at least $\Delta=1$, and the endpoint
bound holds with zero loss. On this example
[correcting the owners](Correcting-Owners.md#the-switching-example-after-correction)
removes the alternation altogether. A stronger universal
conclusion would need to exploit the large excess or control
the freedom of choosing the representatives.
