# The marked quadratic range with every logarithmic exponent below a half

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Masking and restriction](Masked-Speeds.md) · [Centered comparison](Centered-Comparison.md#sampling-and-centering) · [Winding test](Mixed-Winding.md#a-test-allowing-zeros)

## The bound

Let $N$ binary labels on the $m$-sets of $2m$ points be opposite
at complements, with label distance at most $2s+1$ on every
exchange, where $s$ is a nonnegative integer. For each fixed
$\gamma<1/2$, uniformly in $s$,
$$
                (N-2ms)_+\ll_\gamma
                       \sqrt m/(\log m)^{\gamma/2}.              \tag{1}
$$
Consequently the exact price on $KG(2k+2,k)$ at demand
$d+e(S)$ is $W+2d+2$ for arbitrary nonnegative integer
weights of total $W$ whenever
$$
       \min(k,\#\{i:e_i>0\})\le d^2(\log d)^a
$$
for any fixed $a<1/2$ and all sufficiently large $d\le k$.
Indeed the [palette reduction](Beyond-Square-Root.md#the-price-consequence)
from a saving gives $N-2ms=2d+1$ for $m=k+1$ or after
projection to at most $\lceil(\#\{i:e_i>0\}+1)/2\rceil$
if smaller. Summing the edge bound along a shortest path to
the complement yields $m\ge2d+1$. Now take $a<\gamma<1/2$
in (1) to get a contradiction. The ordinary construction
and the stars give the upper price.

The [previous unconditional range](Centered-Comparison.md#the-price)
gave $a<1/3$. The extra saving here comes from smoothing the
assignments of the repeated bad changes, after masking good
changes predictive of the same bad directions. This improves
the rate of approximating a reading by a gradient. To use
that improved rate, **take both factors of the mixed area
to be exact gradients**. The product error now includes the
product of two residuals, which can be paid up to the new
range.

## Recovering gradients from the smoothed assignment

Take $1/3<\gamma<1/2$ and suppose $\Delta=N-2ms\ge0$.
Use [the masked restriction](Masked-Speeds.md#parameters-and-restriction)
with its parameters $\alpha,\beta,\beta',L,\rho,t,h$ and
$n\sim m$. Write $v=1-t$,
$$
 l=\log(1/\rho),\quad \epsilon=\rho^\gamma,\quad
 K=\lceil40l\rceil,\quad
 \Lambda=K\log l/\epsilon,\quad p=\Lambda/\sqrt n .
$$
Suppose for a contradiction that $\Delta\ge4\epsilon\sqrt n$
at arbitrarily large $m$. The masked list $F^*$ satisfies
$$
     \Pr\{D_{F^*}(x,-x)<\epsilon\sqrt n\}\ll_A L^{-A}            \tag{2}
$$
for every fixed $A>0$, by (2) there and the pointwise bound
$h^8\sqrt n$ on the number of masked labels per vertex.

Allocate every label of the list independently to a uniform
slot in $[K]$. Keep this allocation fixed until the final count.
Use the [independent thresholds and parity samples](Masked-Speeds.md#independent-thresholds-and-parity-samples)
with probability $p$. Denote the resulting pattern by $A(x)$.
Use $N_q$ as in [the square estimate](Masked-Speeds.md#the-square-estimate),
with the outside norm also averaging a uniform anchor $o$ on the
same cube, independent of $x$. All estimates before (10) below
hold uniformly in the allocation.

For any antisymmetric reading $a$ of magnitude at most one on
steps from a sublist of slots, let $a_i(x)$ be its value on
the step from $x$ to $x^i$. Use the anchored potential
$$
 P_{a,0}=-\tfrac12\mathcal L^{-1}\sum_i \mathcal D_i a_i,\qquad
 P_a(x)=P_{a,0}(x)-P_{a,0}(o),\qquad R_a=\delta P_a-a,
$$
where $\mathcal D_i=(I-\operatorname{flip}_i)/2$,
$\mathcal L=\sum_i\mathcal D_i$, the inverse is zero on constants,
and $\delta_i P=P(x^i)-P(x)$. The same anchor is used for
all readings. Put $u=\rho\sqrt t+\rho^2 l$. We claim
$$
               N_1(R_a)\ll\Lambda^2 u,\qquad
               N_2(R_a)\ll\Lambda^2\rho l .                    \tag{3}
$$

Indeed by the [directional identity](Free-Squares.md#a-directional-cofill-with-two-norms)
$$
    (R_a)_j=-\int_0^1\sum_i\mathcal D_i Q_q A_{ij}\,\frac{dq}{q},
        \qquad A_{ij}=\mathcal D_i a_j-\mathcal D_j a_i .
$$
For each of the three classes of squares in (14) of the
square estimate, use its natural matrix $A$ and assignment
$A_{ij}=\mathcal D_i\mathcal D_j C_{ij}$ separately. In either
norm $N=N_1,N_2$, the integrand before $dq/q$ has bounds
$$
            \frac{q}{\sqrt{1-q^2}}N(A),\qquad
            \frac{q}{1-q}N(C).                                 \tag{4}
$$
The first is conditional Bessel as in that identity.
For the second use $\mathcal D_i^2=\mathcal D_i$ and split
$Q_q=Q_{\sqrt q}Q_{\sqrt q}$. Apply the same bound first to
$\mathcal D_j Q_{\sqrt q} C_{ij}$ as a matrix, retaining
each $j$ by placing the columns on separate coordinates of
the target, then to the sum in $i$.

* For markers split at $1-n^{-8}$. The second bound on the
  first interval gives $O(Lh^6)$ and the first bound on the
  final interval gives $O(n^{-4}n)$.
* For other exceptions split at $1-\rho^4$. The corresponding
  bounds are $O(l)N(C)$ on the first interval and
  $O(\rho^2\Lambda^2)$ on the final interval.
* For the persistent class the first bound on the entire
  integral gives $O(\Lambda^2\rho)$ for $N_2$. For $N_1$
  use the first bound just for $v^2<q<1$, at cost
  $O(\sqrt t\,\Lambda^2\rho)$. On $0<q\le v^2$ apply the
  second bound at $q/v$ with $Q_v C$ in place of $C$,
  using $Q_q=Q_{q/v}Q_v$. This costs $O(lh)$ by (15)
  of the square estimate.

These are (3). By the second norm version of (15), even in
$N_2$ the persistent part alone costs only
$O(\sqrt t\,\Lambda^2\rho+lh)$. Thus the other exceptions
are the remaining obstacle to the same improvement for the
whole residual in second norm.

Also split $a$ into its part on good steps
without markers and its remainder, and correspondingly
$P_a=P_{\rm good}+P_{\rm rest}$. For $j_0=\lceil l\rceil$ we have
$$
             N_{j_0}(P_{\rm good})\ll\Lambda l^{3/2},\qquad
             N_2(P_{\rm rest})\ll\Lambda\rho .                           \tag{5}
$$
Indeed the conditional mean norm of the good part is
$O(\Lambda)$ off the exponentially small exception of the
exchange array bound. For the rest the second norm is
$O(\Lambda\rho+h^7)$ by (4) and the marker estimate of
[the masking proof](Masked-Speeds.md#independent-thresholds-and-parity-samples).
Apply [the anchored potential bounds](Anchored-Products.md#an-anchored-potential)
directly to these two inputs.

## A product of two potentials

Take readings $a,b$ on disjoint sublists, each evaluated
on either the sheet at $x$ or the sheet at $-x$. For
complemented evaluations use the same anchored function
evaluated at $-x$. Put
$$
           w(x,y)=\tfrac12(P_a(x)+P_a(y))\,\delta P_b(x,y)
$$
with sheet choices understood. Define
$$
           E_0=\Lambda^3 u l^{3/2}+\Lambda^4\rho^2 l^2 .
$$
Then
$$
 \begin{aligned}
   dw-\mathcal A(a,b)&\text{ has an assignment of mean cost }
                                                        O(E_0),\\
   N_1(2w_i-2P_a(x)b_i-a_i b_i)&\ll E_0 .                     \tag{6}
 \end{aligned}
$$
Here $\mathcal A$ is the [mixed area](Mixed-Lift.md#a-mixed-area-formula),
a sum of products on consecutive edges. The first assertion
uses the identity $dw=\mathcal A(\delta P_a,\delta P_b)$
since the circulation of $\delta P_b$ vanishes. Expand
$\delta P_a=a+R_a$ and $\delta P_b=b+R_b$ and assign each
error term to the common corner of the two edges. Its array
norm is bounded by a constant times the product of the two
edge norms there.

Conditionally on the matching and $x,o$, the sample randomness
of the two factors is independent. Thus a product of residuals
costs $O(\Lambda^4\rho^2 l^2)$ by the second norms in (3).
A residual times a reading costs
$O(\Lambda^3 u+\Lambda^3\rho^2 l)$, using its first norm
against good activations without markers and its second norm
against the rest, as for (5). The exceptional exchange array
event costs a negligible amount by Cauchy–Schwarz and trivial
bounds on activations.

For the second assertion the difference is
$$
             2P_a R_b+R_a b+a R_b+R_a R_b
$$
with products on a single edge. The same estimates pay for
all but the first term. For this term use (5), taking second
norms on $P_{\rm rest}$ and
Hölder on the good part. Indeed
$$
             N_{j_0/(j_0-1)}(R_b)\ll\Lambda^2 u
$$
by interpolation of (3), since $(\rho l/u)^{2/j_0}=O(1)$.
This proves (6). Our choices ensure
$$
         K^3 E_0=o(1),\qquad K^{9/2}\Lambda^3u=o(1),\qquad
         K^3\Lambda^2\rho=o(1),                                 \tag{7}
$$
since $1+\alpha/2>3\gamma$ and $2>4\gamma$.

## Comparison and phase

Write $A=A(x), B=A(-x)$ and $e,f$ for their respective steps.
Use the [integer comparison and symmetric reading](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
$$
 T(A,B)=\sum_{j=1}^K A_j\prod_{i<j}(1-A_i-B_i),\qquad
 R(e,f)=\text{the reading in (6) there}.
$$
Use the [ordered path expansion](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape)
of the mixed comparison
$$
                U(e,f)=\sum_\nu c_\nu a_\nu(e)b_\nu(f),
                      \qquad \sum_\nu|c_\nu|\le4K^3.
$$
The two readings of each product are bounded by one on
disjoint sublists. On elementary steps, changing at most one
slot each, $U$ is the mixed difference of $T$ when the first
moving slot precedes the second and zero otherwise.

Use the field $w_\nu^{AB}$ of (6) for $a_\nu$ on the first
sheet, $b_\nu$ on the second, with $w_\nu^{BA}$ its value
on the complemented edge. Put
$$
 \begin{split}
  z(x)&=\mathbf1_{\{A\ne B\}}(-1)^{T(A,B)},\\
  W&=R+2\sum_\nu c_\nu(w_\nu^{AB}+w_\nu^{BA}).
 \end{split}
$$
Then $z$ is odd and $W$ is antisymmetric and invariant under
complementing both ends. By (6),(7), the difference of $dW$
from the raw circulation
$$
 \Gamma=\sum_{\rm steps}R+
       2\sum_\nu c_\nu\left(\mathcal A(a_\nu^A,b_\nu^B)
                              +\mathcal A(a_\nu^B,b_\nu^A)\right)
$$
has assigned mean cost $o(1)$.

We need the congruence
$$
                2\sum_\nu c_\nu w_\nu^{AB}
                        \equiv U(e,f) \pmod 2                   \tag{8}
$$
up to errors of mean Euclidean norm $o(1)$ over directions.
For each slot $j$ use the maximum over all abstract elementary
steps $f$ changing slot $j$,
$$
        Z_j(x)=\max_f\operatorname{dist}
              \left(\sum_\nu c_\nu P_{a_\nu}(x)b_\nu(f),
                                                    \mathbb Z\right).
$$
This is independent of all sampling and threshold randomness
in slot $j$ since the contributing first readings omit it.
By the [simultaneous phase estimate](Centered-Comparison.md#simultaneous-control-of-the-phases),
$$
            \mathbb E Z_j\ll
                \sqrt K\,(K^3\Lambda^2 u+\Lambda\rho+h^7).      \tag{9}
$$
Indeed apply the maximum inequality (5) there to the $2\pi$
phases of the sums with the unanchored potentials. Their
chord differences from the common anchor control $Z_j$.
Holding slot $j$ at zero, if the first step is elementary,
the expression with $a_\nu$ in place of $\delta P_{a_\nu}$
is an integer simultaneously for every $f$. Thus the gradient
cost is at most $O(K^3\Lambda^2 u)$ by (3). A non-elementary
step requires a marker or an active bad step, with first norm
$O(h^7+\Lambda\rho)$, giving (9).

By the second estimate of (6), whenever $f$ is elementary the
residue error in (8) is bounded by $2 Z_j$ on steps moving
slot $j$, zero on stationary second steps, plus errors of mean
norm $O(K^3E_0)$ in all cases. On second steps with markers
or active bad changes use bounded residues at cost
$O(h^7+\Lambda\rho)$. Every remaining nonconstant second step
uses a good raw activation of its slot. At fixed matching and
$x,o$ the conditional mean norm of such raw activations for
a given $j$ is $O(\Lambda)$ except on the exponentially small
exchange array exception, independently of the variables in
$Z_j$. Use this upper bound without conditioning on absence
of markers. Since $Z_j\le1/2$, summing (9) with this multiplier
costs
$$
          O(K^{9/2}\Lambda^3u+K^{3/2}\Lambda^2\rho)+o(1)=o(1)
$$
by (7). This proves (8) and similarly its complemented version.
On elementary steps with all first patterns distinct from all
second patterns, the [comparison congruence](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
now gives the desired phase increment of $z$ up to these errors.

## Counting the remaining squares and edges

We have $|\Gamma|\ll1+K^3$. If either pattern fails to trace a
tree, assign by [the square estimate](Masked-Speeds.md#the-square-estimate)
at cost $O((1+K^3)(h^6+\Lambda^2\rho))=o(1)$.
For other squares with $\Gamma\ne0$ we will need adjacent
active steps with changes witnessed by distinct labels, where
the two steps can use either sheet. The cost of any such
assignments at their common corner with **at least one marker
or one bad raw witness** is $o(1)$ including the bound on
$|\Gamma|$. Indeed if a marker is used, (13) of the masking
proof applies. For two bad raw changes count pairs directly
at cost $O(p^2\mathbb E B_*^2)$ before the circulation factor,
where $B_*$ adds the bad counts on the two sheets. For a good
and a bad raw change, group by good label and sum over bad
witnesses. The bound is $O(p^2\sqrt n\,\mathbb E B_*)$
up to the exponentially small exception. Both are sufficient
by (4) of that proof and (7).

If some pattern step is long, changing more than $K/32$ slots,
it must have a nonconstant neighboring step on some sheet,
since otherwise backtracking gives $\Gamma=0$. The long step
has witnesses in more than $K/32$ different slots. If it
has at least two marker witnesses in distinct changed slots,
one of these is distinct from a witness on the neighboring
step. Otherwise it has at least two unmasked raw witnesses
in distinct slots, forcing it to be bad. Either case is paid
by the preceding estimates.

Suppose all steps are short. By [the ordered path cancellation](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape)
a nonzero $\Gamma$ requires that the two walks, including their
step path intermediates, share a pattern. From any chosen
corner, one can reach any such intermediate on either walk
within two steps, following the shorter route around the square
and using a partial step if necessary. Thus the starting patterns
at **every** corner differ on at most $K/8$ slots. Also by
the adjacent change property in that proof, there are changes
in distinct slots on consecutive steps, one per sheet. Assign
there. The only case left to pay uses two good raw witnesses.

Now average over the slot allocation. Condition on the matching,
corner and thresholds so $F^*$ is fixed. The probability of at
most $K/8$ differing slots, even after prescribing the sampling
and slots of up to two witnesses, is at most
$$
       J(x)=\mathbf1_{\{D_{F^*}(x,-x)<\epsilon\sqrt n\}}
                                              + C2^{-K/3}.      \tag{10}
$$
Indeed the [preallocation Fourier bound](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
applies since $\exp(-2p(\epsilon\sqrt n-2)/K)=O(l^{-2})$
and $K=O(l)$. Each point mass at a far pair is $O(2^{-K})$
and the Hamming ball has size at most $2^{2K/3}$ by the binary
entropy bound. Thus for any two specified distinct good raw
labels, the probability of both being sampled and having a
near pair of patterns is at most $p^2 J(x)$. Group by the
two labels, using the sums of square roots of multiplicities
on both sheets. The remaining assigned cost is at most
$$
                 O((1+K^3)\Lambda^2\,\mathbb E J)+o(1)=o(1)
$$
by (2), $K\ge40l$ and the exchange array estimate. This
finishes the bound on $\Gamma$.

For the phase error
$|z(x^i)-z(x)\exp(\pi\mathrm i W_i(x))|$, ignore steps with a
marker or active bad change on either sheet at the same
$o(1)$ cost as before. On the remaining elementary steps (8)
and its complement pay for the error unless some first and
second patterns coincide. In that case the starting patterns
differ in at most two slots. If both steps are stationary,
the comparison residues still give the claimed bound, also
when both values of $z$ vanish. Otherwise use one sampled
good raw witness in (10), at total cost
$O(\Lambda\,\mathbb E J)+o(1)=o(1)$.

Hence the mean norm of the phase error and the assigned
mean cost of $dW$ both tend to zero. By (10) the mean of
$|z|^2$ tends to one. This contradicts the
[winding test allowing zeros](Mixed-Winding.md#a-test-allowing-zeros)
and proves (1).
