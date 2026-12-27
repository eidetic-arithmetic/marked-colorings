# Dyadic intervals in the marked comparison

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Endpoint estimates](Endpoint-Log-Range.md) · [Directional estimates](Directional-Residuals.md) · [Symmetric correction](Full-Log-Range.md#a-symmetric-correction-of-the-product)

## The bound

Let $N$ binary labels on the $m$-sets of $2m$ points be opposite
at complements. Suppose every exchange changes at most $2s+1$
labels, where $s$ is a nonnegative integer. Uniformly in $s$,
$$
       (N-2ms)_+\ll\sqrt{m/\log m}\,(\log\log m)^{5/3}.          \tag{1}
$$
For arbitrary nonnegative integral point weights of sum $W$,
the exact price on $KG(2k+2,k)$ at demand $d+e(S)$ is **$W+2d+2$**
for all sufficiently large $d\le k$ when
$$
         \min(k,|\operatorname{supp}e|)\le
                c\,d^2\log d/(\log\log d)^{10/3}
$$
for some absolute $c>0$. Indeed the [palette reduction](Beyond-Square-Root.md#the-price-consequence)
from a saving gives excess $2d+1$ in dimension between $2d+1$
and $1+\min(k,|\operatorname{supp}e|)$. The increasing bound
in (1) gives a contradiction for sufficiently small $c$.
Use the ordinary construction and the point stars for the upper bound.

We use the [logarithmic range proof](Full-Log-Range.md),
with three changes. Telescope both sides of the ordered
comparison on sibling intervals. Keep the probability that
a change falls in the required interval, including for a bad
change on the opposite side of a square. Finally use contraction
for random signs on the phases, so a maximum over the second
steps does not multiply the main cost by the square root of
the number of slots.

## Scales and independent slots

Argue along a sequence contradicting (1) by an unbounded factor.
Take the [adaptive restriction and first grouping](Two-Thirds-Range.md#a-list-of-square-root-size)
with $n\sim m$ and
$$
 \begin{gathered}
 L=\log n,\quad \rho=L^{-1/2},\quad l=\log(1/\rho),\qquad
 \epsilon=D\rho l^{5/3},\quad D\to\infty,\quad D\le l^{1/12},\\
 K=2^{\lceil\log_2(40l)\rceil},\quad
 \Lambda=8K/\epsilon,\quad p=\Lambda/\sqrt n,\quad
 \eta=\Lambda\rho,\quad J=Dl,\quad t=\rho^2 J,\quad
 v=1-t,\quad h=\exp(-l\sqrt D).
 \end{gathered}
$$
Choose $D$ slowly enough that $N-2ms\ge10\epsilon\sqrt n$.
In particular
$$
      \eta\asymp l^{-2/3}/D,\qquad K\eta^3 J=O(D^{-2}).          \tag{2}
$$
As in [the endpoint proof](Endpoint-Log-Range.md#rates-in-the-directional-argument),
$1/t\le L$, $h$ beats every inverse power of $L$ and
$\exp(-c'tL)$ beats every power of $h$ for any fixed $c'>0$.
Thus the [masking estimates](Two-Thirds-Range.md#scales-for-the-masked-estimates)
apply and the masked list of $\lceil\sqrt n\rceil$ labels has
distance at least $\epsilon\sqrt n$ between antipodes outside
an event of negligible probability. Throughout, negligible
means $O_A(L^{-A})$ for every fixed $A$.

In each of the $K$ slots independently sample each label with
probability $p/K$ and take the parity of its masked bits.
Use independent uniform thresholds as in
[the masking proof](Masked-Speeds.md#independent-thresholds-and-parity-samples),
now per label and slot. For a reading on a sublist of slots
set the reading to zero if some label was selected twice in
that sublist. This rule uses only its own sublist. On the
event $\mathcal D$ of no repetition anywhere, which has
probability $1-O(\sqrt n\,p^2)$, every reading is unchanged.
Use the winding test multiplied by $\mathbf1_{\mathcal D}$.
Estimates of nonnegative costs for separate terms may drop
this indicator. In particular readings on disjoint sublists
use independent samples even when their slot allocations
are included in the sample.

To apply the directional estimates to a reading on $s'$ slots,
condition on no repetition in that sublist. Each label is
selected independently with probability
$$
             \frac{s'p/K}{1+(s'-1)p/K}\le p,
$$
with its slot chosen uniformly there. One may preassign slots
independently first, so all the previous bounds uniform in
the allocation still apply, and Jensen allows its average
inside the outer norms. The conditional probability a label
is selected in a given interval of $rK$ slots is at most $rp$.
This also holds if only some of the interval is in the sublist.
Selection and threshold are independent. On the complement
of the conditioning event take all contributions for this
reading to be zero.

## Telescoping on two intervals

Use the [binary comparison](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
$$
 T(A,B)=\sum_{h'=1}^K A_{h'}\prod_{u<h'}(1-A_u-B_u).
$$
On each step $e$ choose the increasing or decreasing path of
its changes with equal probabilities. Write $e_I$ for the
step spanning the subpath in a consecutive interval $I$,
allowing a stay. Write $\mathcal K$ for the mixed difference
of $T$. The [ordered path comparison](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape)
is exactly
$$
 U(e,f)=\sum_{I,J'}\mathbb E_{\rm paths}\mathcal K(e_I,f_{J'}),
                                                                    \tag{3}
$$
where $I,J'$ are the left and right children of each internal
node of the complete binary tree on the ordered slots.
In fact every ordered pair $i<j$ lies in just one such
rectangle and both sums of increments telescope, in either
path order. In particular $|U|\le2(K-1)$ since $T$ is binary.
Thus the [raw square expression](Mixed-Winding.md#cancellation-on-a-product-of-trees)
satisfies $|\Gamma|\ll K$.

For one rectangle expand $1-A_u-B_u$ as the mean of the
two signs $1-2A_u,1-2B_u$. Each terminal summand of $T$
has total coefficient mass one and uses disjoint sets of
slots on the two sides in every product. The mixed difference
takes the increment of each factor on its own subpath.
Averaging the two path orders on each side independently
gives antisymmetric readings, since reversing the step
interchanges the orders. Each uses only its own slots,
as the slots before or after its interval are evaluated at
the appropriate endpoint. Divide the two increments by
two for unit bounds. This gives
$$
              \sum_{\nu\ {\rm in\ rectangle}} c_\nu a_\nu(e)b_\nu(f),
              \qquad \sum_{\nu\ {\rm in\ rectangle}}|c_\nu|\le4K.
$$
Crucially, each reading vanishes unless a slot in its own
interval changes. At width $r=|I|/K=|J'|/K$ there are $1/(2r)$
rectangles. Hence the sums of $|c_\nu|r^2$ and $|c_\nu|r$
are $O(K)$ and $O(K\log K)$ respectively. For an elementary
$f$ moving slot $j$, only one rectangle per level can contribute,
with $j\in J'$, so the sum of $|c_\nu|r$ over these terms is
$O(K)$. All contributing first readings omit slot $j$.

## What an interval saves

Use the [mixed norms and operators](Directional-Residuals.md#setup).
Thus $N_q$ takes the Euclidean norm, then the conditional mean
over the sample, then the outer $q$-norm over matching, uniform
corner and independent uniform anchor. For a reading $a$ of
width $r$ (vanishing unless some slot of the indicated
interval changes), the anchored potential $P_a$ satisfies
$$
  N_2(P_a)\ll r\Lambda,\qquad
  N_b(P_{\rm good})\ll b^{3/2}r\Lambda,\quad
  N_2(P_{\rm rest})\ll r\eta+O_A(L^{-A})                       \tag{4}
$$
for $2\le b\le \lceil l\rceil$. Indeed in the
[potential bound](Anchored-Products.md#an-anchored-potential)
the good activations without markers use $rp$ times the sum
of square roots of good multiplicities, $O(r\Lambda)$ off
the exponentially small exception. Bad activations use $rpB$
where the raw bad count $B$ has second norm $O(\rho\sqrt n)$.
Markers remain negligible. We will need only $b=O(\log l)$.

The residual $R_a=\delta P_a-a$ has a split $R_a=V_a+U_a$
with
$$
 \begin{aligned}
     N_2(V_a)&\ll r\eta^2\sqrt J,
        &N_2(Q_v|V_a|)&\text{ negligible},\\
     N_2(U_a)&\ll r\Lambda^2\rho^3 J .
 \end{aligned}                                                   \tag{5}
$$
Here $Q_v$ is cube noise at correlation $v$, and absolute
values inside noise are entrywise. We put **both** outputs
of the class with two bad directions into $V_a$, along with
the bad output from the persistent class. For the former use
[(3) of the directional estimates](Directional-Residuals.md#four-kinds-of-square-assignments).
The short interval in the [noise integral](Directional-Residuals.md#two-operator-estimates)
costs $O(\sqrt t\,\eta)$ in second norm, absorbed since
$r\Lambda\ge\Lambda/K\to\infty$. The long interval and the
smoothed absolute residual are negligible, using (7) there
with the output derivative. Marker and small remainder terms
are negligible in second norm as in
[the split residual](Directional-Residuals.md#the-split-residual).
They may be placed in $U_a$.

For the persistent class we sharpen the natural row bound
(2) of the directional estimates by a factor $r$. A persistent
square has parallel bad edges in direction $i$ and parallel
good edges in direction $j$. At a fixed corner $x$ let $D_i$
be the raw changes on $i$. The raw changes of the two good
steps, at $x$ and $x^i$, are each empty or a single label.
The other bad edge has its raw changes contained in the union
of these three sets, by closure for every bit.

For a nonzero circulation, two distinct sampled raw labels
occur in that union, one can be taken from a good step,
and at least one is sampled into the required interval.
Here are details including the marker case. Outside the marker
class, the [assignment argument](Masked-Speeds.md#assignments-and-natural-norms)
gives distinct raw witnesses on adjacent active sides, and
some good side is active since there are at least three active
sides. If the interval change has no raw witness in the
interval, it must come from a marker of a label $c$ in that
interval. In the remaining marker configuration of that
argument, every active side transverse to this marker has
an unmasked raw change of $c$, and at least one is active.
Thus in all cases the interval has a sampled raw witness.
Choose a good witness and an interval witness if different.
If they coincide, include any other distinct witness. The
result is a pair of distinct labels, at least one from a
good step and at least one in the interval. They need not
be on the same edge.

The probability for such a prescribed pair, allowing either
label the interval role, is at most $2rp^2$. For fixed bad
$i$, group the good directions $j$ by a good label at either
endpoint and a second label in $D_i$, or by the ordered pair
of good labels at the two endpoints. The
[simultaneous exchange arrays](Free-Squares.md#good-and-bad-edges)
bound the sum of square roots of these multiplicities by
$O(\sqrt n(|D_i|+1))$ off their exponential exception.
By the triangle inequality, the expected row norm at $i$
is therefore at most $C rp^2\sqrt n(|D_i|+1)$ there.
Summing over bad $i$ and using the second norms of the bad
count and moving errors gives
$$
 \left\|\mathbb E_H\sum_{i\ {\rm bad}}
          |A_{i\bullet}|_2\right\|_2\ll r\Lambda^2\rho          \tag{6}
$$
for the natural persistent half circulation $A$. This proof
also works for a bounded charge supported on these squares
requiring an interval change.

On good outputs use (6) with the short integral estimate
(6) of the [operator bounds](Directional-Residuals.md#two-operator-estimates),
at cost $O(t)$ times the right side of (6) here, **in second
norm**. Flipping the input $i$ preserves the row norm since
the class is the same at every corner and the half circulation
only reverses sign. This gives the $U_a$ estimate. On bad
outputs use $O(\sqrt t)$ times (6). The smoothed absolute
value and long integral are negligible by the original
smoothed column estimate and (7) of the operator bounds.
This proves (5). In particular $N_2(R_a)\ll r\eta^2\sqrt J$
since $\rho\sqrt J=o(1)$.

All bounds with negligible right side still apply if we
ignore the interval requirement. The proofs use only the
original uniform estimates with the smaller sampling
probabilities above. In particular we retain the
[strong sample moment split](Directional-Residuals.md#strong-sample-moments-of-potentials)
for use inside noise.

## Cost of the symmetric correction

Take two readings $a,b$ from one product in (3), evaluated
on either sheet of the matching cube. Write $\bar P$ for the
average over a square and $\operatorname{mid}$ for the average
on an edge. Use the [symmetric correction](Full-Log-Range.md#a-symmetric-correction-of-the-product)
$$
                   w=\operatorname{mid}(P_a)b+
                                 R_a\operatorname{mid}(P_b).
$$
We claim that in the [winding test with smoothed errors](Full-Log-Range.md#conventions-and-a-test-with-smoothed-errors)
both $dw-\mathcal A(a,b)$ and the edge error
$2w-2P_a(x)b-ab$ cost at most a constant times
$$
           r^2\eta^3 J+r\eta^3\sqrt J\,(\log l)^{3/2},          \tag{7}
$$
up to negligible terms. The samples of the two sublists are
independent conditional on the outer variables. This allows
multiplication of the conditional mean norms.

First consider $\bar P_a\,db$. We give the rates in the
[potential times circulation proof](Full-Log-Range.md#a-potential-times-a-circulation).
The negligible assigned classes, high tails and long noise
intervals cost negligibly by exactly that proof. In particular
the [multiplication through noise](Directional-Residuals.md#multiplying-a-smoothed-row)
uses just polynomial bounds in $L$ on the low part, available
here with its independent sample.

* For the persistent part, the natural sum of bad row norms
  after multiplication is at most
  $C(1+N_2(P_a)+N_2(R_a))r\Lambda^2\rho$
  in first norm, by (6). Indeed, visiting the opposite corner
  along the bad input row $i$ uses a residual at $x^i$.
  Changing variable by this flip leaves the natural row norm
  unchanged. The other residuals are at $x$.
  Since $r\Lambda\gg1$, the result is $O(r^2\Lambda^3\rho)$.
  As in the [short and long intervals](Full-Log-Range.md#finishing-the-circulation-estimate),
  the good output gains $t$ from summing input rows, the bad
  output gains $\sqrt t$ twice, once in the residual and once
  in testing it after noise. This costs $O(r^2\eta^3J)$.
* For two bad directions use the original assigned norms
  $O(\eta^2),O(\eta)$ at first and second order. Interpolate
  to the conjugate of $b_0=\lceil\log l\rceil$ with loss
  $\eta^{-2/b_0}=O(1)$. Pair against (4) at $b_0$ for the
  good potential and at second order for the remainder.
  This costs $O(r\Lambda\eta^2(\log l)^{3/2})$ before the
  factor $\sqrt t$ in the winding test. In moving to other
  corners, bounded increments cost $O(\eta^2)$ and residuals
  at the assigned corner cost $O(\eta N_2(R_a))$. For the
  opposite corner, visit first along an active bad direction
  and sum by that row as in the
  [opposite-corner estimate](Full-Log-Range.md#short-noise-intervals).
  This too costs $O(\eta N_2(R_a))$ since at the other end
  of that edge the expected count of sampled bad changes is
  bounded by $pB$ in the second sublist. These costs fit the
  same bound. Multiplying by $\sqrt t$ gives the second term
  in (7).

The same argument applies to $\bar P_b\,da$. By the identities
in [(8) of the symmetric correction](Full-Log-Range.md#a-symmetric-correction-of-the-product),
the only remaining circulation error is the area of the two
residuals. Products of residuals on consecutive edges or
on one edge cost $O(r^2\eta^4 J)$ by (5). In the edge identity
the remaining products are $2R_a b$ and $2R_a P_b(x)$.
On good steps without markers the first costs negligibly
by Jensen with the probability at most $p$ of activation of
the very same edge. More explicitly the cost is bounded by
$O(\sqrt p\, N_1(R_a))$. Otherwise use (5) times the second norm
$O(r\eta)$ of bad activations, with negligible marker cost.
For $U_a P_b$ use (5),(4) in second norm, giving
$O(r^2\eta^3 J)$. For $V_a P_b$ use the smoothed test.
The smoothed absolute product is negligible by
[the independent multiplication bound](Directional-Residuals.md#multiplying-a-smoothed-row).
The short interval costs $O(\sqrt t\,r\eta^2\sqrt J\,r\Lambda)$.
This proves (7).

Summing (7) against the coefficient masses costs
$$
  O\big(K\eta^3 J+K\log K\,\eta^3\sqrt J(\log l)^{3/2}\big)
                                                              =o(1)
$$
by (2). There are only $O(K^2)$ total units of coefficient
mass, so all negligible bounds remain negligible.

## Contracting the simultaneous phases

Here is a variant of the [maximum inequality](Centered-Comparison.md#simultaneous-control-of-the-phases).
In its noise proof consider gradient entries of the form
$$
       g_{i,f}(y)=\theta_f(y)\,
               \Phi\!\left(\sum_\nu c_\nu b_\nu(f) X_{i,\nu}(y)\right),
                                                                    \tag{8}
$$
with real inputs and coefficients, $|b_\nu(f)|\le1$,
$|\theta_f|\le1$ and $\Phi$ a fixed complex Lipschitz
function vanishing at zero. **There is no factor depending
on the number of $f$** in the following estimate. On an
interval $I$ of the noise integral for the deviation from
the mean, the contribution to the expected maximum is at most
$$
    C\operatorname{Lip}(\Phi)
        \int_I\frac{dq}{\sqrt{1-q^2}}\sum_\nu |c_\nu|N_1(X_\nu).
                                                                    \tag{9}
$$
Indeed as in that proof, at fixed noisy input $y$ we estimate
$\mathbb E\max_f|\sum_i \xi_i g_{i,f}(y)|$, with independent
centered $\xi_i$ of variance one. Remove the common factor
$\theta_f(y)$ for each $f$. Symmetrize by subtracting an
independent copy of the $\xi_i$ and condition on the magnitudes
$m_i$ of the differences. Apply the Rademacher contraction
principle to the real and imaginary parts with maps
$u\mapsto m_i\Phi(u/m_i)$, using zero for $m_i=0$.
For completeness, for a real map of Lipschitz constant one,
the expected supremum without absolute values cannot increase
under coordinatewise contraction. For one sign, with all other
terms $a_f$ fixed, the two maxima sum to
$\max_{f,g}(a_f+a_g+\phi(u_f)-\phi(u_g))$. Replace the last
difference by $|u_f-u_g|$ and use symmetry in $f,g$.
Iterate and include the zero vector, paying a factor two
for absolute values.

After contraction bound the supremum by the sum over $\nu$
with weights $|c_\nu|$ of the absolute values of the sign
sums of $m_i X_{i,\nu}(y)$. Jensen and $\mathbb E m_i^2=2$
bound these in mean by $\sqrt2\,|X_\nu(y)|_2$.
Integrating proves (9). We may use different decompositions
of the gradient on different ranges of $q$.

Fix a slot $j$. As in the [phase calculation](Full-Log-Range.md#phases-and-the-final-count),
let $f$ run over all oriented elementary steps moving $j$.
Use the unanchored potentials in
$$
   v_f(x)=\exp\left(2\pi\mathrm i\sum_\nu
                       c_\nu P_{a_\nu,0}(x)b_\nu(f)\right).
$$
Only terms omitting slot $j$ on the first side occur.
Restrict to no repeats on the slots other than $j$,
an event independent of that slot. Hold slot $j$ at zero
on the first sheet. On every elementary first step the
linear combination of the $a_\nu$ in this expression is an
integer for every $f$ by (3). Thus $\mathcal D_i v_f$
has form (8) on these directions with $\theta_f(y)=v_f(y)$,
$\Phi(z)=(1-\exp(2\pi\mathrm i z))/2$ and $X_\nu=R_{a_\nu}$
restricted to the elementary directions. The gradient
argument takes place before using the anchor.

On $q>v$ use (9) on the whole elementary part, gaining
$O(\sqrt t)$. On $q\le v$ replace the inputs to $\Phi$ by
the $U_{a_\nu}$ parts of (5). Apply (9) with these inputs
at the original correlation $q$. The difference in gradient
entries is bounded uniformly in $f$ by
$C\sum_\nu |c_\nu||V_{a_\nu}|$ entrywise. On this interval
it costs negligibly by [the long interval of the maximum
inequality](Full-Log-Range.md#conventions-and-a-test-with-smoothed-errors),
factoring out $Q_v$ and using (5). Here even the old factor
$\sqrt K$ on the negligible term is harmless.

For non-elementary first steps use the ordinary maximum
estimate with smoothing, costing $O(\sqrt K\sqrt t\,\eta^2)$
up to negligible terms. Indeed apart from markers there must
be two distinct sampled raw changes in a bad direction, and
[their count and smoothed bound](Full-Log-Range.md#phases-and-the-final-count)
apply without change. We have thus proved
$$
 \mathbb E\,\mathbf1_{\mathcal D_{-j}}\max_f
       \operatorname{dist}\left(\sum_\nu c_\nu P_{a_\nu}(x)b_\nu(f),
                                                   \mathbb Z\right)
   \ll K\eta^2\rho J+\sqrt K\,\eta^2\rho\sqrt J                 \tag{10}
$$
where $\mathcal D_{-j}$ omits slot $j$ in the no-repeat
condition. Indeed the distance to integers is bounded by
a constant times the chord from the common anchor, costing
at most twice the expected maximum deviation from the mean.
Use $\sum|c_\nu|r=O(K)$ here for the fixed $j$.

Insert an actual good elementary second step without markers.
The conditional mean norm of its possible raw activations
in slot $j$ is $O(\Lambda/K)$ off the exponentially small
exception, independently of everything in (10) at fixed outer
variables. Sum over $j$. The total phase cost from this
substitution is $O(K\eta^3 J)=o(1)$. For bad activations
and markers use bounded phase discrepancies at cost $O(\eta)$
up to negligible terms, as in the logarithmic range proof.

## The winding contradiction

On $\mathcal D$ take the [same odd test and even field](Full-Log-Range.md#phases-and-the-final-count)
$$
 z=\mathbf1_{\{A\ne B\}}(-1)^{T(A,B)},\qquad
 W=R+2\sum_\nu c_\nu(w_\nu^{AB}+w_\nu^{BA}),
$$
where $B=A(-x)$, $R$ is the symmetric comparison reading,
and $BA$ denotes evaluation of the same field at the
complemented edge with the same anchor. Equations (7),(10)
and the elementary congruence of the comparison pay for
all corrections. It remains to check the raw circulation
$\Gamma$ and close pairs of patterns. We detail the changes
in [the final count](Full-Log-Range.md#remaining-raw-terms).

On squares with a non-tree walk choose a sheet with this
property and use the assignment of that sheet. For a unit
bounded charge on these squares the proof of (5) applies
with $r=1$, using **no** interval condition. It only uses
the unsigned support estimates and that the natural square
charge changes sign under a flip of either direction. The
charge may depend on both sheets. Indeed each natural matrix
is a corner-independent choice of class with the alternating
signs, and the assigned entry is supported at the chosen
corner as in [the directional representation](Directional-Residuals.md#four-kinds-of-square-assignments).
For the $U$ part of the resulting residual use the direct
first norm. For $V$ use the smoothed test, gaining $\sqrt t$.
By $|\Gamma|\ll K$ this costs $O(K\eta^2\rho J)=o(1)$
apart from negligible terms. Markers with distinct adjacent
witnesses cost negligibly, and two adjacent bad raw witnesses
from distinct labels cost $O(K\eta^2)=o(1)$ by (2).

For a step changing more than $K/32$ slots with a good
neighboring witness, use $T_0=\epsilon\sqrt n/l^{1/3}$.
For raw count at most $T_0$, after fixing the two witnesses
the remaining mean is at most $8K/l^{1/3}$, giving the
factor $\exp(-\Omega(K\log l))$ as in the
[long-step estimate](Endpoint-Log-Range.md#raw-counts).
For counts above $T_0$ use
[the growing moment](Endpoint-Log-Range.md#moments-at-growing-orders)
with $b=\lfloor l/2\rfloor$. Since
$T_0/(b\rho\sqrt n)\gg l^{1/3}$, the total expected raw
count above threshold is at most
$\rho\sqrt n\exp(-\Omega(l\log l))$. The resulting
$O(K\Lambda^2\rho\exp(-\Omega(l\log l)))$ is negligible.

On the remaining short tree walks (3) is the original ordered
comparison, so a nonzero raw circulation requires at most
$K/8$ differing slots and adjacent changes on distinct slots,
one per sheet. Conditional on $\mathcal D$ the global
selection probability per label is
$p'=p/(1+(K-1)p/K)\sim p$ with uniform allocation. For this
count we can generate a single independent threshold per
label before allocating, as this gives the same distribution.
Even after prescribing up to two selected labels and their
slots, the [preallocation bound](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
on the probability of this small distance is
$$
 H(x)=\mathbf1_{\{D_{F^*}(x,-x)<\epsilon\sqrt n\}}+C2^{-K/4}.
$$
Indeed $\exp(-2p'(\epsilon\sqrt n-2)/K)\le e^{-15}$ for large
$n$. Multiplying $2^{2K/3}$ by $((1+e^{-15})/2)^K$ suffices.
Thus grouping the good directions by their label as in the
linked final count costs
$O(K\Lambda^2(\mathbb E H+\rho\sqrt{\mathbb E H}))+o(1)=o(1)$.
The exceptional elementary edge phases require at most two
differing slots with a good activation, costing
$O(\Lambda\mathbb E H)+o(1)$. These rates use $K\ge40l$.

The mean of $\mathbf1_{\mathcal D}|z|^2$ tends to one by
the same separation estimate, contradicting the
[winding test](Mixed-Winding.md#a-test-allowing-zeros) with
the costs just proved. This gives (1).
