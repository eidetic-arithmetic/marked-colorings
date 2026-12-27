# A two-thirds logarithmic gain by grouping labels twice

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Masking proof](Masked-Speeds.md) · [Smoothed gradient estimate](Half-Log-Range.md#recovering-gradients-from-the-smoothed-assignment) · [Comparison on short steps](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape)

## The theorem

Let $N$ binary labels on the $m$-sets of $2m$ points be opposite
at complements, with label distance at most $2s+1$ on every
exchange, where $s$ is a nonnegative integer. Uniformly in $s$,
$$
        (N-2ms)_+\ll
            \frac{\sqrt m\,(\log\log m)^3}{(\log m)^{1/3}}.      \tag{1}
$$
In particular the exact price on $KG(2k+2,k)$ at demand
$d+e(S)$ is $W+2d+2$ for arbitrary nonnegative integer
weights of total $W$, for all sufficiently large $d\le k$
and an absolute $c>0$ whenever
$$
       \min(k,\#\{i:e_i>0\})\le
                    c\,d^2\frac{(\log d)^{2/3}}{(\log\log d)^6}.
$$
This includes $d^2(\log d)^a$ for every fixed $a<2/3$.
Indeed the [palette reduction](Beyond-Square-Root.md#the-price-consequence)
from a saving gives $N-2ms=2d+1$ with $m=k+1$ or after
projection to at most $\lceil(\#\{i:e_i>0\}+1)/2\rceil$ if
smaller. A shortest path to a complement gives $m\ge 2d+1$,
so (1) contradicts the displayed range for sufficiently small
$c$. Use the ordinary construction and the stars for the upper
price.

This obtains the rate of the
[conditional result on repeated changes](Persistent-Changes.md#a-necessary-obstruction-to-the-two-thirds-range)
without its extra hypothesis. There are two changes from the
[half range](Half-Log-Range.md#the-bound). Group by parities
once **before masking** as well as after, to reduce the size
of the list without any loss from a tail bound. Also smooth
the assigned circulation inside the winding test itself. This
allows a product with only one potential, avoiding a product
of two second-moment errors.

## A list of square root size

Take $\Delta=N-2ms\ge0$ and the same adaptive restriction
and designated errors as in the
[masking proof](Masked-Speeds.md#parameters-and-restriction)
through (1) there. Keep the whole additional list $F_0$ before
its reduction. With $n\sim m$ the remaining dimension, put
$$
 \begin{aligned}
     L&=\log n,\qquad \rho=L^{-1/2},\qquad l=\log(1/\rho),\\
     \epsilon&=\rho^{2/3}l^3,\qquad K=\lceil40l\rceil,\qquad
     p=\Lambda/\sqrt n,\qquad \Lambda=K\log l/\epsilon,\\
     t&=\rho^2 l^2,\qquad v=1-t,\qquad h=\exp(-l^{3/2}).
 \end{aligned}
$$
Suppose for a contradiction that $\Delta\ge10\epsilon\sqrt n$
along a sequence. By [the adaptive endpoint estimate](Adaptive-Slices.md#result)
with $\delta=1/4$ we have
$$
   \Pr\{D_{F_0}(x,-x)<8\epsilon\sqrt n\}
                            =O(m^{-3/32}/\epsilon).
$$

There is a new list $F$ of $\lceil\sqrt n\rceil$ labels
obtained by taking parities of disjoint subsets of $F_0$,
with
$$
    \Pr\{D_F(x,-x)<2\epsilon\sqrt n\}
                              \ll_A L^{-A}                      \tag{2}
$$
for every fixed $A$. Indeed independently allocate each member
of $F_0$ to a uniform bin and independently retain it with
probability $1/2$. Use the parity of the retained members
per bin. For a pair with at least $8\epsilon\sqrt n$ original
differences, consider the first $\lceil8\epsilon\sqrt n\rceil$
of them in a fixed order. The chance of hitting an earlier
bin at each allocation, given the past, is at most $9\epsilon$.
Hence except with probability $\exp(-\Omega(\epsilon\sqrt n))$
there are at least $6\epsilon\sqrt n$ occupied bins, by the
binomial tail bound. Conditional on all allocations, the parity
differences in bins occupied by differing labels are independent
fair bits by the retention coins. A further binomial tail
proves the claim on average over the choices. Fix one choice
with failure probability at most this average. Every distance
on $F$ is at most the original distance, so the designated
labels together with $F$ still obey the exchange bound.

## Scales for the masked estimates

Apply [the masking proof from the matching cube onwards](Masked-Speeds.md#rare-directions-on-the-matching-cube)
to $F$. This uses (1) of that proof for the designated labels.
Its original constraints on $\alpha,\beta,\beta'$ can be dropped
at the present scales. Here are the rate checks.

* In the score construction, $1/t\le L$, $1/h=n^{o(1)}$,
  and $h$ beats every inverse polynomial in $L$. Thus the
  estimates (8)–(10) there still hold, since the gradient
  costs on the ratios of smoothed functions use only fixed
  powers of $L$ and of $1/h$ as displayed there.
* For the exceptional bad incidences (11), the small-set factor
  $\exp(-c'tL)=\exp(-c'l^2)$ beats every power of $h$.
* The estimates on matching arrays involve only the exchange
  bound and designated errors. The smaller list automatically
  satisfies the polynomial bounds required there.
* Here $M/\sqrt n=O(1)$ in (16) and $1\le\Lambda\le\rho^{-1}$,
  so the final smoothing estimate (15) holds with room.
  In fact it gives
  $$
                 N_2(Q_v |C^{\rm pers}|)\ll h,                 \tag{3}
  $$
  with entrywise absolute values. Its proof majorizes each
  entry by the unsigned witness bound before applying the
  noise operator. To see the second norm, before averaging
  the matching and corner apply Cauchy–Schwarz in $d$ and
  Jensen in the sample after taking out the sampling
  probability $p$ of $d$. This bounds the **square** of the
  conditional mean norm by
  $C p^2 L M\sum_{d,i,a}\mathbb E_H(Q_v f_{dia})^2$
  in the notation of (16) there. Now integrate as in that
  proof.

In particular [the square estimates](Masked-Speeds.md#the-square-estimate)
(14),(15) apply. With $F^*$ the whole masked list we still
have $D_{F^*}(x,-x)\ge\epsilon\sqrt n$ except with probability
$O_A(L^{-A})$ by (2) and the pointwise mask count.

As in [the gradient proof](Half-Log-Range.md#recovering-gradients-from-the-smoothed-assignment),
preassign the labels of $F$ independently to uniform slots
in $[K]$, holding this assignment fixed until the final count.
Use independent thresholds and independent sampling with
probability $p$. Write $N_q$ for the outer $q$th norm of the
conditional sample mean of the Euclidean array norm. The
outer variables are the matching, the uniform corner $x$ and
an independent uniform anchor $o$ on its cube. The sample
includes the thresholds. For any antisymmetric reading $a$ of
magnitude at most one on pattern steps from a sublist, write
$P_a$ for the anchored potential and $R_a=\delta P_a-a$
as in that proof. Its (3),(5) give
$$
 \begin{aligned}
 N_1(R_a)&\ll\Lambda^2\rho^2 l,&
 N_2(R_a)&\ll\Lambda^2\rho l,\\
 N_2(P_a)&\ll\Lambda,&
 N_2(\delta P_a)&\ll\Lambda.                                  \tag{4}
 \end{aligned}
$$
Indeed in the noise integrals $\sqrt t=\rho l$, and the
$O(Lh^6)$ and $O(lh)$ errors there are still negligible.
For $P_a$ use the second norm of the potential operator
directly on the reading, whose second norm is $O(\Lambda)$
by the activation estimates. The gradient bound follows by
adding the second norm of the residual, since $\Lambda\rho l=o(1)$.

## Smoothing inside the winding test

In the [winding test allowing zeros](Mixed-Winding.md#a-test-allowing-zeros)
let a signed square contribution have assignment matrix $C$
so its half circulation up to orientation is
$\mathcal D_i\mathcal D_j C_{ij}$, with
$\mathcal D_i=(I-\operatorname{flip}_i)/2$. The cost of this
contribution in that test can be taken to be
$$
           C_0\left(\sqrt t\,N_1(C)+N_1(Q_v C)\right)            \tag{5}
$$
after averaging. Indeed the proof uses only the mean Euclidean
norm of the directed vector with components
$$
        \tfrac12\sum_i \mathcal D_i\mathcal L^{-1} C_{ij},
                    \qquad \mathcal L=\sum_i\mathcal D_i ,
$$
by the [directional representation](Free-Squares.md#a-directional-cofill-with-two-norms).
In its noise integral, the interval $v<q<1$ costs
$O(\sqrt t\,N_1(C))$ by conditional Bessel. In $q\le v$
use $Q_q=Q_{q/v}Q_v$ and change variable to $q/v$, giving
the remaining cost by (11) of that proof. This is linear
before taking norms. We may use (5) for selected contributions
and the usual $O(N_1(C))$ for others, without requiring that
individual contributions be circulations of separate fields.

In particular any bounded charge of magnitude at most $D$
on the non-tree squares of a sublist costs
$$
                          O(D\Lambda^2\rho^2 l)                 \tag{6}
$$
in this test. Indeed on persistent squares use (3),(5) and
$N_1(C^{\rm pers})\ll\Lambda^2\rho$ for the unsigned indicator
assignment. On the others the ordinary first norm costs
$O(h^6+\Lambda^2\rho^2)$. This proof allows an arbitrary
dependence of the bounded multiplier on the other slots
or the anchor.

## Moving a random potential through noise

For a random real function $P$ on the cube let $y$ be obtained
from $x$ by noise of correlation $v$. The following bound
keeps the sample expectation on the inside:
$$
 \left\|\mathbb E_{H,y\mid x}|P(y)-P(x)|\right\|_2
                       \ll\sqrt t\,N_2(\delta P).                \tag{7}
$$
Here the matching and anchor are held fixed in conditional
expectations, and the random function is sampled independently
of the uniform corner and the noise given those outer variables. First
$N_2(P-Q_v P)\ll\sqrt t\,N_2(\delta P)$ by integrating
$\sum_i\mathcal D_i Q_q\mathcal D_i P$ against $dq/q$ on
$v<q<1$, using the same conditional Bessel estimate.

Take an independent copy $z$ of $y$ given $x$. For the
difference from $Q_v P(x)$, Jensen reduces the claim to
bounding $\mathbb E_{H,y,z\mid x}|P(y)-P(z)|$ in second norm.
Condition on $x$ and the unordered pairs $\{y_i,z_i\}$ for
each coordinate. With $I=\{i:y_i\ne z_i\}$ the two points
are a uniform point and its opposite on a cube with directions
$I$. On that cube the mean difference is at most twice the
mean absolute deviation, hence at most
$C\mathbb E|(\delta P)_I(y)|_2$ by the
[cube first moment inequality](Gaussian-Collision.md#an-approximate-potential-on-the-cube)
at zero correlation. Thus the desired norm is bounded by
$$
       C\left\| \mathbb E_H |(\delta P)_I(y)|_2
                                  \right\|_{L^2(x,y,z)}
$$
by Jensen. Given $y$, move the sample average outside the
conditional second norm by Minkowski. Each $i$ belongs to
$I$ with conditional probability $(1-v^2)/2$, since the
pair $(y,z)$ has correlation $v^2$. This gives (7).

In particular for a matrix assignment $C$ whose sample is
independent of the sample of $P$ given the outer variables,
$$
 N_1(Q_v(P C))\le N_2(P)N_2(Q_v C)
                      +C_2\sqrt t\,N_2(\delta P)N_2(C).         \tag{8}
$$
Subtract $P(x)Q_v C(x)$. For the remainder take absolute
values before averaging over $y\mid x$, giving the product
$|P(y)-P(x)|\,|C(y)|_2$. Condition now on $y$ and use
independence, Cauchy–Schwarz in the outer variables and
(7) with $x,y$ interchanged. The result also holds with
either input evaluated at the complementary point of its
argument. Noise commutes with complementation.

## Products with one potential

For readings $a,b$ on disjoint sublists use
$$
                  w(x,y)=\tfrac12(P_a(x)+P_a(y))\,b(x,y)
$$
with either choice of sheets, always using the same function
at $-x$ when reading the complemented sheet. We claim that
$dw-\mathcal A(a,b)$ costs $O(E_0)$ in the winding test and
$$
        N_1(2w_i-2P_a(x)b_i-a_i b_i)\ll E_0,\qquad
                    E_0=\Lambda^3\rho^2 l^{3/2}.               \tag{9}
$$

A residual times an activation on the other sublist at a
common corner costs $O(E_0)$ in mean norm by (4). Indeed
condition on the outer variables and multiply the two
conditional mean norms by independence. For good activations
without markers use $O(\Lambda)$ off the exponentially small
exception. For the rest take second norms with $O(\Lambda\rho)$
on activations. This proves the edge assertion since its
difference is $(R_a)_i b_i$. It also pays for the area error
in the identity
$$
              dw=\bar P_a\,db+\mathcal A(\delta P_a,b)
$$
by assigning products of consecutive edges to their common
corner. Here $\bar P_a$ denotes the mean on the four corners,
and we used the [mixed area formula](Mixed-Lift.md#a-mixed-area-formula).

Assign each nonzero $db$ to a corner $y$ by the rule in the
square estimates for the second sublist. First pay for
$P_a(y)\,db$. For the persistent part $C$ of the assignment
of $db$, we have $N_2(C)\ll\Lambda^2\rho$ and
$N_2(Q_v C)\ll h$ by (3). Thus (5) with assignment $P_a C$
and (8) give total cost
$$
       O\big(\sqrt t\,\Lambda^3\rho+\Lambda h\big)=O(E_0).
$$
For the other parts use the ordinary first norm of $P_a C$.
In the [split of the potential](Half-Log-Range.md#recovering-gradients-from-the-smoothed-assignment)
the remainder has second norm $O(\Lambda\rho)$ and the good
part has $\lceil l\rceil$th norm $O(\Lambda l^{3/2})$.
For these other parts of the assignment we have
$N_1(C)\ll\Lambda^2\rho^2$ and $N_2(C)\ll\Lambda^2\rho$.
Hölder and interpolation thus cost $O(\Lambda^3\rho^2 l^{3/2})$.
Indeed the interpolation factor to the conjugate of
$\lceil l\rceil$ is at most $\rho^{-2/\lceil l\rceil}=O(1)$,
and the remainder is paired at second norms. Independence
of the samples again suffices in all these estimates.

Finally pay for $(\bar P_a-P_a(y))\,db$ following the
[far-corner argument](Anchored-Products.md#paying-for-the-far-corner).
Number the edges starting at $y$ as $0,1,2,3$ and set
$e_i=|(R_a)_i|$ on this boundary. Comparing on both paths
to the opposite corner gives
$$
         |\bar P_a-P_a(y)|\le C(1+e_0+e_3+\min(e_1,e_2)).
$$
Split the signed contribution proportionally to this majorant.
The bounded part times $db$ is paid by (6). On the marker
class the $e_0,e_3$ parts cost at most a constant times
$N_2(R_a)O(h^6)$ by (14) of the masking proof. On all other
classes both steps $0,3$ in the second sublist are active.
Thus $e_0|db|$ is bounded by four times $e_0$ times the
activation on step $3$, and conversely for $e_3$. Finally
multiply $\min(e_1,e_2)$ by the sum of the four activations
bounding $|db|$, using $e_1$ against steps $0,2$ and $e_2$
against $1,3$. All these products are on consecutive steps
so they cost $O(E_0)$ as before. This proves (9).

## Phase and winding

Use the [comparison and phase construction](Half-Log-Range.md#comparison-and-phase)
with the one-potential fields of (9). Thus $A=A(x)$ is the
sampled pattern, $B=A(-x)$, $z=\mathbf1_{A\ne B}(-1)^{T(A,B)}$
uses the binary comparison, and
$$
        W=R+2\sum_\nu c_\nu(w_\nu^{AB}+w_\nu^{BA}).
$$
Here $R$ is the symmetric reading and the ordered path
expansion has $\sum_\nu|c_\nu|\le4K^3$. This gives an odd
test $z$ and a complement-invariant antisymmetric field $W$.
The cost of the difference between $dW$ and the same raw
circulation $\Gamma$ in the winding test is
$O(K^3 E_0)=o(1)$ by (9). Indeed
$\Lambda=O(\rho^{-2/3}l^{-2}\log l)$.

In the [simultaneous phase proof](Centered-Comparison.md#simultaneous-control-of-the-phases)
the maximum $Z_j$ of the anchored phase error over elementary
second steps at slot $j$ now satisfies
$$
        \mathbb E Z_j\ll
         \sqrt K\,(K^3\Lambda^2\rho^2 l+\Lambda^2\rho^2+h^7).
$$
For clarity, on the first sheet with slot $j$ held constant,
an elementary step gives an integer mixed difference for
every abstract second step moving $j$. Thus (4) times the
absolute coefficient sum controls the phase gradient.
A non-elementary first step requires a marker or two distinct
sampled raw changes on a bad step. The marker norm costs
$O(h^7)$ and the expected count for the latter is at most
$p^2\mathbb E B_{\rm bad}^2=O(\Lambda^2\rho^2)$, writing
$B_{\rm bad}$ for the bad count of (4) in the masking proof.
Now apply the maximum inequality of the simultaneous phase
proof. The readings in $Z_j$ still omit all sampling and
threshold variables at slot $j$.

Substituting actual elementary second steps without markers,
use $O(\Lambda)$ as the conditional mean norm of the good
raw activations of slot $j$ alone, independently of $Z_j$
off the exponentially small exception. Markers and active bad
steps can instead use bounded residues at cost
$O(h^7+\Lambda\rho)$. By (9), as in (8) of the comparison
and phase construction, the residue error in the mixed
comparison is therefore at most
$$
 O\big(K^3 E_0+K^{9/2}\Lambda^3\rho^2 l+
                  K^{3/2}\Lambda^3\rho^2+\Lambda\rho\big)+o(1)
              =o(1)
$$
in mean norm, since $K^{9/2}\Lambda^3\rho^2 l
=O(l^{-1/2}(\log l)^3)$. The same holds for the complemented
order.

## Counting the remaining contributions

We check the rates for the remaining raw terms of the
[comparison construction](Half-Log-Range.md#counting-the-remaining-squares-and-edges).
We have $|\Gamma|\ll1+K^3$. For squares with a non-tree walk
on either sheet apply (6), choosing one such sheet. Their
total winding cost is $O((1+K^3)\Lambda^2\rho^2 l)=o(1)$.
Whenever two adjacent steps have witnesses from distinct
labels, at least one a marker, assign at their common
corner at negligible cost by (13) of the masking proof.

Call a step long if it changes more than $K/32$ slots on
one pattern. A long step needs an adjacent nonconstant step
on some sheet for nonzero $\Gamma$, by backtracking. If at
least two changed slots on the long step have marker witnesses
we can use one distinct from an adjacent witness. Otherwise
the long step has at least $K/32-1$ sampled raw witnesses
and is bad. A neighboring marker witness is paid as above.
A neighboring bad activation witnessed by a raw change is
paid by the expected count bound $p^2\mathbb E B_*^2$ using
distinct witnesses, where $B_*$ adds the two bad counts on
the two sheets. This costs $O(\Lambda^2\rho^2)$ before the
factor $O(1+K^3)$.

For a neighboring good raw change use the
[long-step count](Persistent-Changes.md#long-steps-and-the-final-count).
In detail put $T_0=\epsilon\sqrt n/l^3$. If the raw change
count $d_i$ on the long step satisfies $d_i\le T_0$, after
prescribing the two witnesses at least $K/32-3$ more raw
changes must be sampled. Their mean is at most
$pT_0=K\log l/l^3$, giving a factor
$\exp(-\Omega(K\log l))$ by a binomial tail. This test
depends on the long direction and the two labels and works
simultaneously for all neighboring directions with the chosen
good label. If $d_i>T_0$ use
$$
 \mathbb E\sum_{i\ {\rm bad}}d_i\mathbf1_{\{d_i>T_0\}}
         \ll T_0^{-3}(\rho\sqrt n)^4
$$
by the fourth moment of the designated error count, exactly
as in the long-step count. Grouping by the good raw label
and summing over bad witnesses gives total cost
$$
 O\left((1+K^3)\Lambda^2\rho
    \left((\rho l^3/\epsilon)^3+\exp(-\Omega(K\log l))\right)\right)
          +o(1)=o(1),
$$
using $\rho l^3/\epsilon=\rho^{1/3}$.

For the remaining squares with nonzero $\Gamma$, the short
tree walks require at most $K/8$ differing slots at every
corner, by [ordered path cancellation](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape).
Also there are adjacent active steps with distinct slot changes,
one per sheet. Markers and two bad raw witnesses are already
paid. For a pair with at least one good raw witness, average
the allocation as well. Given the thresholds the
[preallocation estimate](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
gives probability at most
$$
         J(x)=\mathbf1_{\{D_{F^*}(x,-x)<\epsilon\sqrt n\}}
                                        +C2^{-K/3}
$$
of at most $K/8$ differing slots, even after prescribing the
sampling and slots of up to two witnesses. Indeed
$\exp(-2p(\epsilon\sqrt n-2)/K)=O(l^{-2})$ and the entropy
bound on the ball is $2^{2K/3}$. Group by good labels as
before. For two good witnesses use $p^2 J(x)$ per pair
against the product of the two sums of square roots of
multiplicities. For one bad witness use it against the sum
for good labels times $B_*$. The resulting cost is at most
$$
 O\left((1+K^3)\Lambda^2
        \left(\mathbb E J+\rho\sqrt{\mathbb E J}\right)\right)
                       +o(1)=o(1)
$$
by Cauchy–Schwarz, since $\mathbb E J\ll_A L^{-A}+2^{-K/3}$
and $K\ge40l$.

As in the comparison construction, the remaining phase errors
require at most two differing slots at a corner with a good
raw activation, at cost $O(\Lambda\mathbb E J)+o(1)=o(1)$.
The mean of $|z|^2$ tends to one by the same separation bound.
The [winding test](Mixed-Winding.md#a-test-allowing-zeros)
with (5) now contradicts this, proving (1).
