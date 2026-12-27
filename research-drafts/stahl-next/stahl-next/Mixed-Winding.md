# A discrete collision theorem by cancelling mixed areas

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Work on the $n$-sets of $2n$ points. Suppose a palette of binary
labels has Hamming distance at most $2s+1$ on every exchange.
At each point designate $s$ labels, all disjoint across points.
Suppose the sum of the probabilities of disagreement with their
assigned signed point indicators is $o(\sqrt n)$. Let $F$ be any
list of $M=O(\sqrt n)$ **other** labels. No label needs to have
any symmetry under complementation.

For each $\epsilon>0$ there is $\gamma(\epsilon)>0$ such that
$$
       \liminf_{n\to\infty}
       \Pr_x\{D_F(x,x^c)<\epsilon\sqrt n\}\ge\gamma(\epsilon).    \tag{1}
$$
The constant $\gamma$ is independent of the implied constant in
$M=O(\sqrt n)$. We obtain a polynomial dependence up to logarithms.
For $0<\epsilon<1/2$ one may take
$$
                   \gamma(\epsilon)
                =c\,\epsilon^2/\log^2(2/\epsilon)
$$
for an absolute $c>0$.

This gives a discrete proof of the
[price beyond every fixed quadratic range](Beyond-Square-Root.md#the-price-consequence)
by [the endpoint reduction](Paid-Slices.md#the-reduction).
Indeed apply (1) there at half the assumed normalized excess,
then choose $\eta$ small to contradict the upper bound on that
same probability. We obtain $N-2ms\le o(\sqrt m)$ uniformly in
the common weight. In the edge bound one may always take the
binary cut to be parity of the palette cardinality, since an
odd Hamming distance changes that parity.

The [Gaussian proof](Gaussian-Collision.md) works under other
conditions on the exceptional edges. Here the operation is to
**compare a pattern with its opposite by a polynomial using each
sampled slot on just one side in each monomial**. This permits
integration of products with disjoint randomness. The comparison
has an integer correction to its circulation, and the parity
of that same correction repairs the edge phases.

## A test allowing zeros

Take a fixed cube with uniform $x\in\{-1,1\}^n$. Suppose $z(x)$
is complex of modulus at most one with $z(-x)=-z(x)$. Let $w$
be a real antisymmetric edge field invariant under complementing
both ends, in units of half turns. Put
$$
    e_i(x)=|z(x^i)-z(x)\exp(\pi\mathrm i w_i(x))|.
$$
If the circulation $dw$ has an assignment of mean cost $b$ as
in [mixed lift](Mixed-Lift.md), then for an absolute $C$
$$
                  \mathbb E_x |z|^2
                      \le C(\mathbb E_x |e|_2+b).              \tag{2}
$$
This estimate can be averaged over additional randomness.

Indeed take $D_i=(I-\mathrm{flip}_i)/2$ and
$P=\mathcal L^{-1}\sum_i D_iw_i$ as in
[one-corner winding](Owner-Winding.md#moving-a-square-charge-to-one-corner).
The same linear identity for a split assignment gives
$w_i-D_iP=v_i(x)-v_i(x^i)$ with
$\mathbb E_x |v|_2\le C b$, as in
[the directional cofill](Free-Squares.md#a-directional-cofill-with-two-norms).
The potential is even, so $u=z\exp(\pi\mathrm i P/2)$ has mean
zero, and
$$
     2|D_i u|\le e_i+\pi(|v_i(x)|+|v_i(x^i)|).
$$
In the identity
$\mathbb E |u|^2=\mathbb E\sum_i D_i\bar u\,D_i\mathcal L^{-1}u$
use the invariance of $|D_i\mathcal L^{-1}u|$ under flipping $i$
and the [pointwise gradient bound](Cube-Winding.md#a-cube-estimate-for-forms)
$\pi/2$. This gives (2).

## An integer comparison of two patterns

For $A,B\in\{0,1\}^{\ell}$ put
$$
 T(A,B)=\sum_{i=1}^{\ell} A_i\prod_{j<i}(1-A_j-B_j).
$$
This is binary. Read the first slot and use the same rule on
the tail. A pair $00$ keeps the tail answer, $11$ reverses it,
and an unequal pair returns the first bit of that pair. Also
$$
             T(A,B)+T(B,A)=1-\prod_j(1-A_j-B_j),               \tag{3}
$$
so the two answers are opposite whenever $A\ne B$.

A step $e=(A,A')$ is elementary if it is constant or changes
one slot. For two steps $e=(A,A')$, $f=(B,B')$ write
$$
 K(e,f)=T(A',B')-T(A',B)-T(A,B')+T(A,B).
$$
For elementary steps define $U(e,f)=K(e,f)$ if both are
nonconstant and the slot of $e$ precedes that of $f$, and zero
otherwise. We have $K(e,f)=0$ if the two slots are equal, by
the disjoint-variable expansion of $T$. When
$\{A,A'\}\cap\{B,B'\}=\varnothing$, (3) gives
$$
            K(f,e)=-K(e,f),\qquad U(e,f)-U(f,e)=K(e,f).        \tag{4}
$$

We will use an extension of $U$ to arbitrary steps. Expand $T$
into signed monomials with slot sets $I$ on the first side
and $J$ on the second. Always $I\cap J=\varnothing$. For each
$i\in I$, $j\in J$, $i<j$ take the product of the two edge readings
$$
          a(e)=(A'_i-A_i)\prod_{l\in I\setminus\{i\}} A_l,
      \qquad b(f)=(B'_j-B_j)\prod_{l\in J\setminus\{j\}} B_l,
$$
setting a reading to zero if any of the slots in its displayed
product change. These bounded integer readings are antisymmetric.
Summing with the monomial signs $\sigma$ gives
$$
                          U(e,f)=\sum_\alpha\sigma_\alpha
                                    a_\alpha(e)b_\alpha(f).    \tag{5}
$$
This agrees with the definition on elementary steps by taking
the mixed difference of each monomial. The extension away from
elementary steps is defined by (5).

For a step $(A,B)\to(A',B')$ write
$$
 \begin{split}
  2\rho(e,f)={}& T(A',B)-T(A,B)+T(A',B')-T(A,B')\\
               &+T(B',A)-T(B,A)+T(B',A')-T(B,A').
 \end{split}                                                    \tag{6}
$$
This averages the two orders of moving, taking the moving
variable as the first argument of $T$. It is invariant under
exchanging the two patterns, reverses with the step, and has
absolute value at most two. On elementary steps with the
disjointness in (4),
$$
 \rho(e,f)+U(e,f)+U(f,e)
                      \equiv T(A',B')-T(A,B)\pmod 2.           \tag{7}
$$
Indeed $\rho=\Delta_A T-\Delta_B T$ with both increments averaged
at the two values of the other pattern. Their sum is the full
increment, so subtracting it gives $-2\Delta_B T$, congruent
to $K(e,f)$ modulo two. Use (4).

## Cancellation on a product of trees

Consider a four-step closed walk of pairs of patterns. Write
$a^A$ for reading the first pattern steps using $a$, and similarly
for the other choices of reading and pattern. Define
$$
  \Gamma=\sum_{\rm steps}\rho+
         2\sum_\alpha\sigma_\alpha
            \left(\mathcal A(a_\alpha^A,b_\alpha^B)
                       +\mathcal A(a_\alpha^B,b_\alpha^A)\right), \tag{8}
$$
where $\mathcal A$ is the [area on four edges](Mixed-Lift.md#a-mixed-area-formula).
The following three observations are useful.

* On elementary steps $|\Gamma|\le24$, independently of $\ell$.
  This follows by regrouping each of the eight consecutive-edge
  products for each order in (8) using (5), since $|K|\le2$.
  In general $|\Gamma|=O(1+\ell^2 3^\ell)$ by expansion.
* If $\Gamma\ne0$, some consecutive steps change distinct slots,
  one on each step, counting either pattern. Indeed if there are
  no adjacent nonconstant steps, the nonconstant ones cancel
  in reverse pairs and the areas vanish. Otherwise the active
  steps are connected around the four-cycle. If they all change
  only the same slot, the areas vanish by disjointness in (5).
  The two partial increments in (6) are then exact separately
  because $T$ has no term using that slot twice.
* Suppose each pattern walks along edges of a tree of elementary
  steps, allowing stays, and the two trees have disjoint vertex
  sets. Then **$\Gamma=0$**.

To prove the last assertion, on each tree choose a primitive of
each $a_\alpha$ by adding its readings along the unique tree
paths from a root. Denote the primitives by $p_\alpha$. On the
product of the two trees add to $\rho$ the cochain
$$
       2\sum_\alpha\sigma_\alpha
           (p_\alpha(A)b_\alpha^B+p_\alpha(B)b_\alpha^A)
$$
on single-factor steps. Its added circulation around the rectangle
taking $e$ in the first tree, $f$ in the second, then reversing
both in that order, is $2(U(e,f)-U(f,e))=2K(e,f)$.
The circulation of $\rho$ there is $K(f,e)-K(e,f)=-2K(e,f)$.
Thus the corrected form integrates to zero on every closed walk,
since we can commute steps of the two trees then cancel backtracks
in each. For simultaneous steps use the mean of the two orders.
This replaces $p_\alpha$ by the midpoint average on that step
and gives precisely (6) for $\rho$. The midpoint product sums
to the area in (8), by the mixed area identity and the zero
circulation of each $b_\alpha$ on its tree. This proves cancellation.

The optional [finite checks](mixed_winding.py) test the comparisons,
parities, area normalization and cancellation on all pairs of
closed elementary four-step walks up to three slots. Running
`python3 -B mixed_winding.py` gives 256, 7,056 and 102,400 pairs,
with 0, 2,704 and 28,896 nonzero values of $\Gamma$.

## Applying the comparison to the two complementary patterns

It suffices to prove (1) for $0<\epsilon<1/2$. We may assume
$M\ge\epsilon\sqrt n$, since otherwise the probability is one.
Fix $t\ge 4/\epsilon$ and sample
$\ell=\lceil tM/\sqrt n\rceil$ labels independently and uniformly
with replacement. This length is bounded for fixed $t$ and a
fixed implied constant in $M=O(\sqrt n)$. The inclusion probabilities
for one label and for two specified distinct labels are at most
$p=2t/\sqrt n$ and $p^2$. Use the matching, corners, good and
bad edges of [the free-square calculation](Free-Squares.md#good-and-bad-edges).
At a transversal $x$ take the sampled patterns
$$
                A(x)=F_H(x),\qquad B(x)=F_H(-x).
$$
Set $z(x)=(-1)^{T(A(x),B(x))}$ if the two patterns are distinct,
and zero otherwise. This is odd by (3).

For each term of (5) take the edge field $w_\alpha^{AB}$ of
[the mixed area formula](Mixed-Lift.md#a-mixed-area-formula)
using $a_\alpha^A,b_\alpha^B$. The two samples here are independent
since their slot sets are disjoint. Use its antipodal translate
$w_\alpha^{BA}$ for the reversed choice of patterns. Put
$$
     w=\rho+2\sum_\alpha\sigma_\alpha
                          (w_\alpha^{AB}+w_\alpha^{BA}).
$$
It is antisymmetric on reversing the edge and invariant on
complementing both ends. The mixed area formula gives two
estimates.

1. $dw-\Gamma$ has an assignment of mean cost $o(1)$.
2. Modulo two, $w$ differs from $\rho+U(e,f)+U(f,e)$ by errors
   of mean Euclidean norm $o(1)$ over directions. Here $e,f$
   are the two pattern steps on the given edge.

Both hold for the full independent sample. In applying (2) we
can restrict to samples having distinct labels by multiplying
the inequality by the indicator of this event. Its probability
is $1-o(1)$. All estimates of nonnegative error costs can still
be made without conditioning. In the remaining geometric
arguments use distinct labels.

For the edge phase estimate it remains by (7) to consider an
edge with a sampled change. If the change uses a bad edge of
either pattern, the bounded phase error is paid by the expected
number of such edges, at most $p\,\mathbb E[B_0(x)+B_0(-x)]=o(1)$,
where $B_0$ denotes the bad change count called $B$ in (1) of
[free squares](Free-Squares.md#good-and-bad-edges). Otherwise
each pattern takes an elementary step. If the two steps have
disjoint endpoint sets, (7) applies. In the remaining case the
two patterns differ in at most two slots at the initial corner.
An edge with no sampled change has zero phase error since all
the readings vanish and $z$ stays fixed.

### Squares with a bad change

Consider $\Gamma$ on squares on which either pattern changes on
a bad edge. We show that these terms have an assignment of cost
$o(1)$. Constants throughout this paragraph can depend on $\ell$
and $t$. At a vertex put
$$
       B_* = B_0(x)+B_0(-x),\qquad
       K_* = K_0(x)+K_0(-x),
$$
where $K_0$ is the sum of square roots of good label counts
from [the same calculation](Free-Squares.md#good-and-bad-edges).
Thus $\mathbb E B_*=o(\sqrt n)$ and $K_*=O(\sqrt n)$ outside
an exponentially small exception, with polynomial bounds there.

If adjacent sides both have sampled bad changes, assign to their
common vertex. The square root of their number is bounded by
the number of incident sampled bad sides, with conditional mean
at most $pB_*$. Otherwise take a side with a sampled bad change.
For $\Gamma\ne0$ it must have a neighbor with a sampled change,
since otherwise the opposite side only reverses it. If one
such neighbor changes a slot distinct from one of the bad
changes on the chosen side, assign there. Summing over bad
incidences and good labels as in (4) of
[free squares](Free-Squares.md#the-squares-with-nonzero-circulation)
costs $O(p^2 B_* K_*)$ in conditional mean norm.

The only remaining possibility for a nonzero contribution is
that the chosen side itself has a simultaneous good change in
a distinct slot. Indeed otherwise that side and its two
neighbors use just one slot, so the opposite side must also
use only that slot by closure. For this simultaneous case assign
at an endpoint of the chosen side. There are at most $n-1$
squares per such edge, and at most one good change on the
other pattern there, so the conditional cost is at most
$O(\sqrt n\,p^2 B_*)$. All three costs have mean $o(1)$, as
claimed.

### The only remaining squares see a near-collision

Suppose all sampled changes on the square are good. On each
pattern separately the walk is elementary and traces a tree.
Indeed the only other possibility is an alternating square of
two labels with four good steps, excluded by
[the extra Johnson neighbor](Free-Squares.md#the-squares-with-nonzero-circulation).
If $\Gamma\ne0$, cancellation on the product of trees now
shows that the patterns at some two corners, one from each
walk, are equal. Every corner is within two steps of both,
so at **every** corner $A,B$ differ in at most four slots.
By (8) and the observations after it, $|\Gamma|\le24$ and
we can assign at a corner witnessing two distinct sampled
good changes on consecutive sides. These constants are absolute.

## Counting near-collisions

Put $\beta=\Pr[D_F(x,-x)<\epsilon\sqrt n]$ and call these
corners close. A uniform transversal of a uniform matching is
uniform on the full slice. At a corner which is not close,
even after specifying any two draws, the probability of at
most four differing slots is at most
$$
                     e^4\exp(-t\epsilon/4).
$$
Indeed the remaining draws are independent with expected number
of differences at least $(\ell-2)\epsilon\sqrt n/M\ge t\epsilon/2$.
Apply Markov's inequality to the exponential of minus that number
of differences as a random variable. This bound holds also for
zero or one specified draw.

Thus at fixed matching and corner the probability of sampling
any prescribed pair of distinct labels and seeing at most four
differences is at most
$$
      p^2\big(\mathbf1_{\rm close}+e^4\exp(-t\epsilon/4)\big),
$$
by specifying the two slots and summing. The analogous bound
for one prescribed label uses $p$. The edge errors still to
be counted use one specified good change, and the square terms
use two distinct good changes. Summing the square roots of the
multiplicities for each label or ordered pair of labels bounds
their combined conditional cost by
$$
         C(p K_*+p^2 K_*^2)
           \big(\mathbf1_{\rm close}+e^4\exp(-t\epsilon/4)\big)
$$
with an absolute $C$. Indeed for a pair of labels the number
of possible direction pairs is at most the product of their
good counts, summed over the two sheets. By the uniform bound
for $K_*$ outside the exceptional event, the mean is at most
$C' t^2(\beta+\exp(-t\epsilon/4))+o(1)$ with absolute $C'$.
Also $\mathbb E|z|^2$ after restriction to distinct samples
is at least $1-\beta-e^4\exp(-t\epsilon/4)-o(1)$.

Apply (2). Enlarging the absolute constant, we obtain
$$
              1\le C''t^2(\beta+\exp(-t\epsilon/4))+o(1).       \tag{9}
$$
Take $t=C_0\log(2/\epsilon)/\epsilon$ with sufficiently large
absolute $C_0$. The exponential term including its prefactor
is at most $1/2$. This gives (1). The order of choices is
important. The costs tending to zero may depend on the bound
for $M/\sqrt n$ and on $t$, while the coefficient in (9)
depends on neither.
