# The marked price at every logarithmic exponent below one

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Directional residual estimates](Directional-Residuals.md) · [Comparison construction](Half-Log-Range.md#comparison-and-phase) · [Winding test](Mixed-Winding.md#a-test-allowing-zeros)

## The theorem

For any fixed $\gamma<1$, let $N$ binary labels on the
$m$-sets of $2m$ points be opposite at complements, with label
distance at most $2s+1$ on every exchange, where $s$ is a
nonnegative integer. Uniformly in $s$,
$$
              (N-2ms)_+\ll_\gamma
                          \sqrt m/(\log m)^{\gamma/2}.           \tag{1}
$$
Consequently for arbitrary nonnegative integer weights of
total $W$ and any fixed $a<1$, the exact price on
$KG(2k+2,k)$ at demand $d+e(S)$ is $W+2d+2$ whenever
$$
              \min(k,\#\{i:e_i>0\})\le d^2(\log d)^a
$$
for all sufficiently large $d\le k$. Indeed the
[palette reduction](Beyond-Square-Root.md#the-price-consequence)
from a saving gives $N-2ms=2d+1$ with $m=k+1$ or after
projection to at most $\lceil(\#\{i:e_i>0\}+1)/2\rceil$
if smaller. A shortest path to a complement gives $m\ge 2d+1$.
Now choose $a<\gamma<1$ in (1). The contradiction proves
the lower price, and the ordinary construction and stars
give the upper price.

The [previous range](Two-Thirds-Range.md#the-theorem) reached
$a<2/3$. Here the derivative over a rare index and the
derivative **leaving** that index as output receive different
estimates. We use the latter output against a second inverse
Laplacian, either in the comparison phases or in the winding
test. The mixed area must first be corrected to avoid products
of this output with the changes of a second pattern along
transverse directions.

## Conventions and a test with smoothed errors

Take $2/3<\gamma<1$, $\Delta=N-2ms\ge0$ and the setting of
[the directional estimates](Directional-Residuals.md#setup)
with $\epsilon=\rho^\gamma$. Thus $n\sim m$, $\rho=(\log n)^{-1/2}$,
$l=\log(1/\rho)$, $K=\lceil40l\rceil$, $\Lambda=K\log l/\epsilon$,
$p=\Lambda/\sqrt n$, $t=\rho^2 l^2$, $v=1-t$. Assume
$\Delta\ge10\epsilon\sqrt n$ for arbitrarily large $m$.
Use the same masked parity sample and hold the slot allocation
fixed until the last count. All norms $N_q$ take the Euclidean
norm, then the sample mean, then the outer $q$th norm.

In this proof $\lesssim_*$ allows a factor polynomial in $l$.
Multiplication by any such factor preserves
$(\Lambda\rho)^b=o(1)$ for each fixed $b>0$. As in the
directional estimates $\mathcal S$ denotes quantities
negligible compared with every fixed power of $\rho$.

For an edge error bounded in magnitude by a nonnegative vector
$Y$ we will use either of these costs in a test:
$$
               O(N_1(Y)),\qquad
               O(\sqrt t\,N_1(Y)+N_1(Q_v Y)).                  \tag{2}
$$
To explain the second, let $f$ be any complex function on a
sampled cube with $|f|\le1$. The error is tested against
$\mathcal D_i\mathcal L^{-1} f$, possibly in absolute value.
Indeed
$$
 \mathbb E\mathbb E_H\sum_i Y_i
                   |\mathcal D_i\mathcal L^{-1} f|
   \ll\sqrt t\, N_1(Y)+N_1(Q_vY).
$$
Insert phases of modulus one in the sum and move the operator
by self-adjointness. On $v<q<1$ in the noise integral apply
conditional Bessel. For $q\le v$ pull out $Q_v$ on the
error with phases and majorize the result by $Q_vY$ before
using conditional Bessel at $q/v$. This proves (2) and the
first bound follows from the full integral.

In the [winding test allowing zeros](Mixed-Winding.md#a-test-allowing-zeros)
with odd $z$ and even antisymmetric field $W$, the proof
tests the phase error
$|z(x^i)-z(x)\exp(\pi\mathrm i W_i(x))|$ and the absolute
residual of $W$ against just such a gradient. Thus we may
use (2) separately for contributions to both. More precisely,
for a contribution to the circulation with natural half
circulation matrix $A$ and assignment $C$, the corresponding
contribution to the residual up to an absolute constant is
$$
          \mathcal B(A)_j=\mathcal D_j\mathcal B(C)_j            \tag{3}
$$
as in [the split residual](Directional-Residuals.md#the-split-residual).
No separate closure is required, by linearity. We can also
use the ordinary assignment cost $O(N_1(C))$ directly as in
the original winding test.

We will use a second consequence of the same noise split.
For $D$ complex functions $f_d$ let
$Y_i=\max_d|\mathcal D_i f_d|$. Then
$$
 \mathbb E\mathbb E_H\max_d |f_d(x)-f_d(o)|
    \ll\sqrt{\log(2D)}
                  \big(\sqrt t\,N_1(Y)+N_1(Q_vY)\big),         \tag{4}
$$
where the functions here do not depend on the independent
uniform anchor $o$. Indeed use the
[maximum inequality proof](Centered-Comparison.md#simultaneous-control-of-the-phases)
on each interval. On $q\le v$ the input
$Q_v\mathcal D_i f_d$ to its Rademacher bound has maximum
over $d$ at most $(Q_v Y)_i$. The unsmoothed cost
$O(\sqrt{\log(2D)}N_1(Y))$ is also available. Both costs
can be combined by splitting the gradient proportionally
to nonnegative majorants in the integral representation.

## A potential times a circulation

Take bounded readings $a,b$ on disjoint sublists, on either
choice of sheets. Write $P=P_a$ for the anchored potential
and $\bar P$ for its average over the corners of a square.
We claim
$$
       \bar P\, db\quad\text{costs}\quad
                     \lesssim_*\Lambda^3\rho^3+\mathcal S       \tag{5}
$$
in the winding test. The two samples are independent given
the matching, corner and anchor. Use the
[four classes of assignments](Directional-Residuals.md#four-kinds-of-square-assignments)
for $db$ and put $A,C$ for their natural and assigned forms.
Use (8) of the directional estimates, in particular
$N_2(R_a)\lesssim_*\Lambda^2\rho^2$ where $R_a=\delta P_a-a$,
and $N_2(P_a)\ll\Lambda$ by the potential operator bound.
The classes are taken from the second sublist alone.

### Negligible assigned classes

For markers and the small remainder we have $N_2(C)\in\mathcal S$.
We explain why the far corners also cost negligibly.
For the small remainder $N_2(A)=O(\Lambda^2)$ by the
[natural bound](Masked-Speeds.md#assignments-and-natural-norms).
More precisely this bound holds for the unsigned indicator
of its non-tree squares. Thus we may discard the tail in
[(11) of the strong moment estimate](Directional-Residuals.md#strong-sample-moments-of-potentials)
at cost smaller than any prescribed inverse power of $L$.
Assign each of its four terms to its own corner and use
$N_2(P_{\rm tail})N_2(A)$. For the low part with conditional
second norm at most $L^{C(A_0)}$ pointwise, any evaluation
at a corner of the assigned square costs at most
$L^{C(A_0)}N_1(C)$ in ordinary assignment cost. Indeed take
the conditional second moment in the first sample for each
array entry before summing squares, keeping the assignment
fixed by the second sample. This proves the negligible bound.

For markers start at the assigned corner $y$, taking the
incident marker edge first. Bound the other three values
of $P$ using $|P(y)|$, three bounded increments and
the absolute residuals on the two incident steps and on
the step after the marker. The terms at $y$ are negligible
by $N_2(C)$ and second norms of the first sublist. For the
remaining residual assign at the other endpoint of the marker.
The bounded circulation times this residual costs at most
a constant times the product of its norm and the norm of
the marker indicators of the other sample at this corner.
Their conditional mean norm is negligible pointwise by
[the marker estimate](Masked-Speeds.md#independent-thresholds-and-parity-samples).
This suffices. Absolute majorants split across corners allow
the signed term to be split proportionally.

### Short noise intervals

For the other two classes, let $A',C'$ be the natural and
assigned matrices after multiplication by $\bar P$. We have
$$
 \begin{array}{ll}
 \text{two bad directions}& N_1(C')\lesssim_*\Lambda^3\rho^2,\\
 \text{persistent}&
 \displaystyle\mathbb E\mathbb E_H \sum_{i\ {\rm bad}}
                  |A'_{i\bullet}|_2\lesssim_*\Lambda^3\rho .
 \end{array}                                                    \tag{6}
$$
The second bound includes $N_1(A')$ up to a factor two since
every entry has exactly one bad index. These also hold when
the multiplier uses the low part in the split (11) there,
chosen with magnitude at most $|P|$.

To see the estimates, at the given natural corner $x$ use
$$
 |\bar P|\le |P(x)|+C\left(1+|R_a(x)|_2+
           \min(|R_a(x^i)|_2,|R_a(x^j)|_2)\right)
$$
on the square with directions $i,j$, by both paths to
the opposite corner. This bound holds also for the low
average. For the persistent estimate use $x^i$ with $i$
the bad direction and change corner by that flip in the
sum over $i$. The norm of each corresponding row of $A$
is unchanged. Thus the residual at that neighbor has the
same cost bound as at the original corner. Using (2) of
the directional estimates and independence gives total
cost $O((1+N_2(P)+N_2(R_a))\Lambda^2\rho)$.

For two bad directions, the part $|P(x)|$ uses the
[good and remainder split](Half-Log-Range.md#recovering-gradients-from-the-smoothed-assignment)
of the potential. Its good part has $\lceil l\rceil$th norm
$O(\Lambda l^{3/2})$ and its remainder second norm
$O(\Lambda\rho)$.
The conditional mean norm of $C$ has first and second norms
$O(\Lambda^2\rho^2)$ and $O(\Lambda\rho)$. For the good part
interpolate these two bounds to the conjugate of $\lceil l\rceil$,
losing only a constant since $(1/(\Lambda\rho))^{2/\lceil l\rceil}
=O(1)$. For the remainder the product of second norms costs
$O(\Lambda^2\rho^2)$. For the residuals on incident steps use
the second norm of $C$. For the opposite corner choose $i$
an **active bad direction** at the assigned corner $x$.
Such a direction exists in both cases in class 3, including
the case where assignment moved along this very edge. Thus
at $x^i$ it is still active and bad with a sampled raw witness.
Use the individual residual $|(R_a)_j(x^i)|$ for the last
step. Sum the row norms over $i$ before replacing $x$ by $x^i$.
At fixed $i$ the norm over $j$ of this product is at most
a constant times $|R_a(x^i)|_2$ times the indicator of
a sampled bad raw change at direction $i$. After changing
corner and summing, the expected norm is at most
$C N_2(R_a)\|pB\|_2\lesssim_*\Lambda^3\rho^3$, writing $B$
for the raw bad count in the second sample's sheet. This
proves (6).

### Finishing the circulation estimate

Treat $P_{\rm tail}$ of the strong moment split as above
using the natural unsigned matrix in second norm. The cost
can be made smaller than any desired power of $\rho$. For
the low part, (6) remains valid. Also for the persistent
class with bad output index $i$ we have
$$
                 N_1(Q_v\mathcal R((C')^{g,b}))
                                           \in\mathcal S,       \tag{7}
$$
and likewise on both indices in the class of two bad directions.
Indeed each corner value of the low part has conditional
second norm at most a fixed power of $L$. Apply Minkowski
as in [the smoothed row multiplication](Directional-Residuals.md#multiplying-a-smoothed-row).
This still applies with a different evaluation corner for
each entry, since the second moment over the first sample
passes inside the sum of squares in a column. Now use (1),(3)
of the directional estimates. This argument for the low part
applies at any fixed truncation power.

For two bad directions, (6),(7) suffice by
[smoothing the assigned contribution](Two-Thirds-Range.md#smoothing-inside-the-winding-test).
Its cost is $O(\sqrt t\,N_1(C')+N_1(Q_v C'))$.

For the persistent class use (3) here. The integral over
$q\le v^2$ is negligible by (7), factoring out $Q_v$ and
using two Bessel estimates as in
[the operator bounds](Directional-Residuals.md#two-operator-estimates).
Indeed $N_1(Q_v|C'|)$ is negligible also for the transpose.
On the good output component the remaining integral for
$\mathcal B(A')$ costs $O(t)$ times the second line of (6)
by summing the bad input rows. On the bad output component
the ordinary bound gives $O(\sqrt t)$ times that same line.
But its residual after taking absolute values and applying
$Q_v$ has negligible first norm, by (7) and
[(7) of the operator bounds](Directional-Residuals.md#two-operator-estimates)
with the extra output derivative. Here $N_1(C')$ is
polynomial in $L$ since the low part has uniform polynomial
conditional second norm. Apply the second cost in (2) for
this residual, gaining another $\sqrt t$. Thus both components
cost $\lesssim_*\Lambda^3\rho^3$ apart from negligible terms.
This proves (5).

## A symmetric correction of the product

For the same readings $a,b$ put
$$
         w=\operatorname{mid}(P_a)b+R_a\operatorname{mid}(P_b),
$$
where the midpoint is the average of the two endpoint values.
By the [mixed area identity](Mixed-Lift.md#a-mixed-area-formula),
$$
 \begin{aligned}
 dw&=\bar P_a\,db-\bar P_b\,da+\mathcal A(a,b)
                                          -\mathcal A(R_a,R_b),\\
 2w-2P_a(x)b-ab&=2R_a b+2R_aP_b(x)+R_aR_b .                   \tag{8}
 \end{aligned}
$$
Indeed $dR_a=-da$ and the mixed parts
$\mathcal A(R_a,b)$ and $\mathcal A(b,R_a)$ cancel.
The products on the second line are entrywise on an edge
starting at $x$.

The difference $dw-\mathcal A(a,b)$ costs
$\lesssim_*(\Lambda\rho)^3$ by (5) and the second norms
of both residuals, assigning products on consecutive steps
to their common corner. The edge difference in (8) has the
same cost in (2), as follows.

* The product $R_aR_b$ uses the two second norms. For $R_a b$
  the bad and marker activations of $b$ have second norm
  $O(\Lambda\rho)$ so these costs suffice. On good steps
  without markers the conditional probability of activation
  in each coordinate is at most $p$. Since this product
  uses the **same** edge, Jensen in the second sample gives
  cost $O(\sqrt p\,N_1(R_a))$, negligible.
* For $u_a P_b(x)$ with the split in
  [(8) of the directional estimates](Directional-Residuals.md#the-split-residual)
  use the first norm $N_1(u_a)\lesssim_*\Lambda^2\rho^3$
  against the good part of the potential, interpolating
  to the conjugate of $\lceil l\rceil$ as before. The ratio
  of second to first norm bounds is at most $O(1/\rho)$.
  Use the second norm $N_2(u_a)\lesssim_*\Lambda^2\rho^2$
  against the remaining potential part of second norm
  $O(\Lambda\rho)$.
* For $r_a P_b(x)$ use the second cost of (2). The ordinary
  first norm is $\lesssim_*\Lambda^3\rho^2$ by multiplication
  of second norms. By (12) of the directional estimates
  the vector of absolute values after $Q_v$ averaging of
  the absolute product has negligible first norm, since
  $N_2(Q_v|r_a|)$ is negligible. This gives the required
  extra factor $\sqrt t$.

In these applications edge phase discrepancies can always be
majorized by a constant times the absolute real difference,
since the exponential is Lipschitz.

## Phases and the final count

Use [the comparison and phase construction](Half-Log-Range.md#comparison-and-phase)
with the new product (8). In that notation the patterns are
$A=A(x)$ and $B=A(-x)$, the odd test is
$z=\mathbf1_{A\ne B}(-1)^{T(A,B)}$, and the antisymmetric
complement-invariant edge field is
$$
             W=R+2\sum_\nu c_\nu(w_\nu^{AB}+w_\nu^{BA}),
$$
with the symmetric reading $R$ and the
[ordered path expansion](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape).
Use the same anchor in every potential, evaluating the same
anchored function at $-x$ on the complemented sheet. The
comparison has $\sum_\nu |c_\nu|\le4K^3$. By (8) and its
cost estimates, the discrepancy from the same raw circulation
$\Gamma$ has winding cost $\lesssim_*(\Lambda\rho)^3=o(1)$.
The second line of (8) pays for the error in replacing
$2w_\nu$ by $2P_{a_\nu}(x)b_\nu+a_\nu b_\nu$ on either
sheet, also at total cost $o(1)$.

Use the [simultaneous phase estimate](Centered-Comparison.md#simultaneous-control-of-the-phases)
with (4) above in place of the original maximum inequality.
For each slot $j$ the maximum
$$
     Z_j(x)=\max_f\operatorname{dist}
        \left(\sum_\nu c_\nu P_{a_\nu}(x)b_\nu(f),\mathbb Z\right)
$$
over abstract elementary steps $f$ moving slot $j$ satisfies
$$
                     \mathbb E\mathbb E_H Z_j
                               \lesssim_*\Lambda^2\rho^3 .     \tag{9}
$$
Indeed holding slot $j$ at zero on the first sheet, an
elementary first step gives an integer mixed comparison for
every $f$. Thus in applying (4) to the $2\pi$ phases of
the unanchored functions, the gradient of each phase is
bounded on these edges by $C\sum_\nu |c_\nu||R_{a_\nu}|$.
Use the unsmoothed bound on the components $u_{a_\nu}$ and
the smoothed bound on $r_{a_\nu}$, with the same rates
as in (8) of the directional estimates. Here the maximum
involves at most $2^K$ functions. The common anchoring gives
(9) from chord differences.

For a non-elementary first step add a bounded indicator to
the majorant. A marker costs negligibly in first norm.
Otherwise there are two distinct sampled raw changes in a
bad direction. The first norm of this indicator is bounded
by the expected count $p^2\mathbb E\sum_{i\ {\rm bad}} d_i^2
\ll\Lambda^2\rho^2$. For its smoothed norm, directions in
the exceptional set $I$ of
[(4) of the directional estimates](Directional-Residuals.md#four-kinds-of-square-assignments)
cost negligibly by that very bound and $d_i\le 2t_i$ on
bad directions. On the remaining directions use (5) there
on each indicator, summing the squares and using the count
just obtained. Thus the smoothed norm is negligible and
(4) again gives the rate in (9).

The quantities $Z_j$ omit all randomness in slot $j$.
Substituting an actual good second step without markers
and moving slot $j$, we may bound the conditional mean
norm of the good raw activations of that slot alone by
$O(\Lambda)$ outside the exponentially small exception.
This is independent of $Z_j$ given the outer variables.
Thus the residues of the terms with $2P_{a_\nu}(x)b_\nu$
are paid at total first norm $\lesssim_*\Lambda^3\rho^3$
by (9) and $Z_j\le 1/2$. Markers and active bad changes
on either sheet use bounded phase residues at cost
$O(\Lambda\rho)+\mathcal S$. These costs and the previous
edge costs can be used together, by the triangle inequality
on chords, even when different terms are being paid by
different options of (2).

### Remaining raw terms

We repeat the [final count](Two-Thirds-Range.md#counting-the-remaining-contributions)
with the new rates. We have $|\Gamma|\ll1+K^3$. When a
pattern fails to trace a tree, use
[(6) of the two-thirds proof](Two-Thirds-Range.md#smoothing-inside-the-winding-test)
at cost $O((1+K^3)\Lambda^2\rho^2 l)=o(1)$. The estimate
there uses only the masked bounds, still valid here.
Adjacent witnesses from distinct labels with at least one
marker can be paid negligibly by
[the marker estimate](Masked-Speeds.md#independent-thresholds-and-parity-samples).
Two neighboring bad raw witnesses of distinct labels cost
$O((1+K^3)p^2\mathbb E B_*^2)=o(1)$ by counting, where
$B_*$ adds the raw bad counts on the two sheets.

If some step changes more than $K/32$ slots on one sheet
and $\Gamma\ne0$, there is a nonconstant neighboring step.
Unless already paid by the preceding cases, the long step
has at least $K/32-1$ distinct sampled raw changes and
the neighbor has a good raw witness. Use
$T_0=\epsilon\sqrt n/l^3$. For $d_i\le T_0$ the same
binomial tail after prescribing the two labels gives the
factor $\exp(-\Omega(K\log l))$. For $d_i>T_0$ take a fixed
integer $b\ge2$ so large that
$$
                    1-2\gamma+(b-1)(1-\gamma)>0 .
$$
On bad steps $d_i\le2(u_i(x)+u_i(x^i))$ where $u_i$ counts
designated errors owned in pair $i$. The
[adaptive moment bound](Adaptive-Slices.md#result) gives
$$
      \mathbb E\sum_{i\ {\rm bad}}d_i^b
                    \ll_b \mathbb E U^b\ll_b(\rho\sqrt n)^b
$$
with $U=\sum_i u_i$. Thus the cost after grouping by the
good labels is
$$
 \ll_b (1+K^3)\Lambda^2\rho
       \left((\rho l^3/\epsilon)^{b-1}
                  +\exp(-\Omega(K\log l))\right)+o(1)=o(1).
$$

For two short tree walks and $\Gamma\ne0$, the
[ordered path property](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape)
requires at most $K/8$ differing slots at every corner
and adjacent changes on distinct slots, one on each sheet.
Now average also over slot allocation, with thresholds fixed.
By the [preallocation Fourier estimate](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
the probability of at most $K/8$ differing slots after
prescribing up to two sampled witnesses and their slots is
at most
$$
      J(x)=\mathbf1_{\{D_{F^*}(x,-x)<\epsilon\sqrt n\}}
                                                + C2^{-K/3}.
$$
Indeed $\exp(-2p(\epsilon\sqrt n-2)/K)=O(l^{-2})$ and the
ball bound is $2^{2K/3}$. We have
$\mathbb E J\ll_A L^{-A}+2^{-K/3}$ for every fixed $A$ by
[the masked list separation](Two-Thirds-Range.md#scales-for-the-masked-estimates).
For two good raw witnesses pay $p^2J(x)$ per pair against
the sums of square roots of multiplicities. For one bad raw
witness use $B_*$ on its side in place of this sum. By
Cauchy–Schwarz the remaining cost is at most
$$
   O((1+K^3)\Lambda^2(\mathbb E J+\rho\sqrt{\mathbb E J}))+o(1)
                                                           =o(1)
$$
since $K\ge40l$.

On elementary steps where the two pairs of patterns are
disjoint the [integer congruence](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
supplies the required phase relation after the errors
already paid. The remaining phase errors require at most
two differing slots at a corner with a sampled good raw
activation, at cost $O(\Lambda\mathbb E J)+o(1)=o(1)$,
since two stationary patterns give no extra error. The
same separation gives $\mathbb E\mathbb E_H|z|^2\to1$.
The winding test with (2) now gives a contradiction,
proving (1).
