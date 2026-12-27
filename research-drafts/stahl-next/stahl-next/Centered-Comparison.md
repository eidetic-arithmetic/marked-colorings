# A centered comparison with an integral joint phase

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Product estimate](Anchored-Products.md#paying-for-the-far-corner) · [Winding test](Mixed-Winding.md#a-test-allowing-zeros) · [Finite checks](centered_comparison.py)

## The price

Suppose $N$ binary labels on the $m$-sets of $2m$ points are opposite
at complements, and the label distance on each exchange is at most
$2s+1$, for a nonnegative integer $s$. Uniformly in $s$,
$$
       \boxed{(N-2ms)_+\ll
          \frac{\sqrt m\,(\log\log m)^3}{(\log m)^{1/6}}.}       \tag{1}
$$
Consequently for arbitrary nonnegative integer weights of total $W$,
the exact price on $KG(2k+2,k)$ at demand $d+e(S)$ is $W+2d+2$
for sufficiently large $d\le k$ if
$$
      \min(k,\#\{i:e_i>0\})\le
                  c\,d^2\,\frac{(\log d)^{1/3}}{(\log\log d)^6}  \tag{2}
$$
for an absolute $c>0$. In particular **$d^2(\log d)^a$ works for
every fixed $a<1/3$**. The [previous bound](Power-Log-Range.md#the-bound)
gave $a<1/12$. For (2) the same [palette reduction](Beyond-Square-Root.md#the-price-consequence)
gives excess $2d+1$ from a saving, in dimension $m=k+1$ or after
projection to at most $\lceil(\#\{i:e_i>0\}+1)/2\rceil$ if smaller.
Summing along any shortest path to the complement gives $m\ge2d+1$.
Now (1) contradicts (2) for small enough $c$ under the saving assumption.
The upper price comes from the ordinary construction and the stars.

The exponential cost of the products in the comparison is avoided by
centering the bits. This introduces fractions, so rounding the
individual potentials would no longer justify the edge congruence.
Instead we anchor them all at the same point and control the phase of
each **whole mixed difference**. To pay for that phase on an edge we
keep the sampling of the moving slot independent of the phase bound.

## Sampling and centering

Assume along a sequence that $\Delta=N-2ms\ge2\epsilon\sqrt m$, with
$$
 \rho=(\log m)^{-1/2},\quad l=\log(1/\rho),\quad
 \epsilon=\rho^{1/3}l^3,\quad K=\lceil\log_2(1/\rho)\rceil .
$$
We can take the binary cut to be the parity of the number of positive
labels. Use exactly the [free-slice reduction](Power-Log-Range.md#the-choice-of-scales)
with these parameters. It gives $n\sim m$, $s$ designated labels per
point of total mean error $Q=O(\rho\sqrt n)$, and a list $F$ of
$M=O(m^{3/4})$ other labels satisfying
$$
             \Pr_x[D_F(x,-x)<\epsilon\sqrt n]=O(\rho/\epsilon). \tag{3}
$$
Here $x$ is a uniform transversal of a uniform matching on the free
ground and $-x$ its complementary transversal. Only the estimates for
the designated errors and the [endpoint comparison](Paid-Slices.md#only-the-endpoint-errors-enter)
enter this reduction. In particular the mean path cost on the paid
ground is $O(m^{3/8})=o(\rho\sqrt m)$, and the new $\epsilon$ is
allowed by the same Markov bound.

Take $K$ independent slots, each the parity of a subset of $F$ sampled
independently at each label with probability
$$
         u_0=l^{1/4}/(\epsilon\sqrt n),\qquad
         p=K u_0=\Lambda/\sqrt n,\qquad
         \Lambda=O(\rho^{-1/3}l^{-7/4}).
$$
Any sublist of slots has individual and distinct pair inclusion bounds
$p,p^2$ on its union of sampled labels. All estimates of
[anchored products](Anchored-Products.md#parameters-and-estimates)
are for the unconditioned law. Write $\mathcal D$ for the event that
no label occurs in two different slots. Its complement has probability
at most $M\binom K2 u_0^2=o(1)$.

Use $A=A(x)$ for the pattern of slot bits at $x$ and $B=A(-x)$.
Keep the [binary comparison](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
$$
 T(A,B)=\sum_{t=1}^K A_t\prod_{i<t}(1-A_i-B_i).
$$
For a pair of elementary steps $e=(A,A'), f=(B,B')$ (each changes
at most one slot), $U(e,f)$ is the mixed difference
$$
                 T(A',B')-T(A',B)-T(A,B')+T(A,B)
$$
when both steps change a slot and the first slot precedes the second,
and zero otherwise. In particular $U$ is an integer here.

Expand each factor instead as
$$
                   1-A_i-B_i=\tfrac12[(1-2A_i)+(1-2B_i)] .
$$
A term ending at $t$ uses disjoint sets $I,J$ of slots on the two sides,
including $t$ on the first. Its coefficient is $2^{-(t-1)}$.
For each $i\in I,j\in J$ with $i<j$, take the product of the two
edge readings obtained by differencing the factor at $i$ and at $j$
respectively, keeping all other factors on that side. Set each reading
to zero if another factor on its own side changes. Normalize each
differenced factor by two, moving the compensating four into the
coefficient. Thus the cochains $a_\alpha,b_\alpha$ are antisymmetric,
bounded by one, and
$$
       U(e,f)=\sum_\alpha c_\alpha a_\alpha(e)b_\alpha(f),
       \qquad \sum_\alpha |c_\alpha|\le4 K^3.                   \tag{4}
$$
Indeed on elementary steps this is just the mixed difference of the
expansion when the slots are in the right order. For general steps
(4) defines the extension. Each term uses independent samples on its
two sides. For fixed elementary $f$ moving slot $j$, every term
contributing to (4) has **no dependence on slot $j$ in $a_\alpha$**.

## Simultaneous control of the phases

For $d$ complex functions $v_f$ on a sign cube with independent uniform
corners $x,o$ we have
$$
  \mathbb E_{x,o}\max_f|v_f(x)-v_f(o)|
       \le C\sqrt{\log(2d)}\,\mathbb E_x
                   \left(\sum_i\max_f|D_i v_f(x)|^2\right)^{1/2}.  \tag{5}
$$
It suffices to subtract the means and pay a factor two. Apply the
[conditional noise identity](Free-Squares.md#a-directional-cofill-with-two-norms)
to $\sum_iD_i\mathcal L^{-1}D_i v_f=v_f-\mathbb E v_f$.
For $x,y$ correlated at $q$ put $\xi_i=(x_i y_i-q)/\sqrt{1-q^2}$.
After Jensen the conditional sum at fixed $y$ is
$\sum_i\xi_i D_i v_f(y)$ with independent centered variables of
variance one. Subtract independent copies by Jensen and condition on
the magnitudes of the symmetric differences. The expected maximum
of $d$ Rademacher sums is at most $C\sqrt{\log(2d)}$ times the largest
Euclidean coefficient norm by the subgaussian tail and a union bound
on real and imaginary parts. Take the maximum inside the sum of squares,
then average the magnitudes by Jensen using second moment two.
Integrating $dq/\sqrt{1-q^2}$ gives (5).

Let $P_{\alpha,0}$ be the unanchored potential of $a_\alpha$ in
[(2) of the product proof](Anchored-Products.md#an-anchored-potential)
on the first sheet. All potentials use the **same** independent uniform
base corner $o$, so $P_\alpha(x)=P_{\alpha,0}(x)-P_{\alpha,0}(o)$.
For a fixed slot $j$ and every oriented elementary step $f$ moving $j$ put
$$
 q_{f,0}(x)=\sum_\alpha c_\alpha P_{\alpha,0}(x)b_\alpha(f),
 \qquad q_f(x)=q_{f,0}(x)-q_{f,0}(o),\qquad
 Z_j(x)=\max_f\operatorname{dist}(q_f(x),\mathbb Z).
$$
These functions do not use the random subset at slot $j$.
Here $f$ ranges over abstract patterns, before substituting the
random bits on the second sheet.

Write $\mathcal D_{-j}$ for no repeats among slots **other** than $j$.
We claim
$$
     \mathbb E[\mathbf1_{\mathcal D_{-j}} Z_j(x)]
            \ll \sqrt K\,K^3\Lambda^2\rho l .                  \tag{6}
$$
For fixed matching and samples excluding $j$ satisfying this event,
apply (5) to $v_f=\exp(2\pi\mathrm i q_{f,0})$, with at most $2^K$
steps. The maximum chord controls $Z_j(x)$ by the common anchoring.
Compute the step $e$ on the first sheet with slot $j$ held fixed at
zero. This preserves every contributing reading.
If $e$ is elementary, (4) gives an integer for **every** $f$. Thus the
maximum change of the phases is bounded by
$$
          2\pi\sum_\alpha |c_\alpha|\,|(\delta P_\alpha)_i
                                               -(a_\alpha)_i|
$$
in direction $i$, restricted to terms with distinguished second slot $j$.
A non-elementary step requires a bad edge on the first sheet with a
sampled change among the other slots, since on a good edge at most one
raw label changes and there are no repeats in these slots. Add twice
that activation indicator to the majorant. Its mean Euclidean norm is
$O(\Lambda\rho)$. Drop the event indicator from the expectations of
these nonnegative bounds. Now (3) of the product proof and (4) here
prove (6).

### Substituting the actual second step

For each cochain pair take the field
$w_\alpha^{AB}=\operatorname{mid}(P_\alpha^A)(b_\alpha^B)'$
in the [product estimate](Anchored-Products.md#paying-for-the-far-corner).
For $BA$ use the same field at the complemented edge, including the same
base $o$. On the event $\mathcal D$ the error of
$$
              2\sum_\alpha c_\alpha w_\alpha^{AB}
                       \equiv U(e,f)\pmod{2}                   \tag{7}
$$
has mean Euclidean norm over directions, multiplied by the event
indicator, at most
$$
               O(K^3\Lambda^3\rho l^{3/2}
                    + K^{7/2}\Lambda^3\rho l+\Lambda\rho).
$$
Here $e,f$ are the actual steps on the two sheets. Indeed by the
second conclusion of the product estimate the difference before taking
residues equals $2q_f(x)$ up to the first displayed cost when $f$ is
elementary. A constant $f$ gives zero. On a bad edge changing the second
pattern use the bounded residue error and the bad activation estimate.
On a good edge changing slot $j$ use $2Z_j(x)$.

For the last cost, condition on all samples other than slot $j$ and
fix the matching, $x,o$. At the second corner $-x$ the expected
Euclidean norm of good activations of that slot alone is at most $u_0$
times the sum of square roots of good label multiplicities there.
This is $O(u_0\sqrt n)$ off an exponentially small exceptional event,
independently of all the other samples. Keep $\mathcal D_{-j}$ in
place of $\mathcal D$ for this upper bound. Multiply (6) by this
factor and sum over $j$, using $K u_0\sqrt n=\Lambda$. The exception
costs a negligible amount since $Z_j\le1/2$. This proves (7) with the
stated error. Complementing gives the other order. A phase estimate
just for a fixed $f$ would leave dependence on the chosen step.

## The final winding bound

Let $R(e,f)$ denote the symmetric edge reading called $\rho(e,f)$ in
[(6) of the comparison](Mixed-Winding.md#an-integer-comparison-of-two-patterns).
Use
$$
 z(x)=\begin{cases}(-1)^{T(A,B)}& A\ne B,\\0&A=B,\end{cases}
 \qquad w=R+2\sum_\alpha c_\alpha(w_\alpha^{AB}+w_\alpha^{BA}).
$$
Then $z$ is odd and $w$ is an antisymmetric edge field invariant
under full reversal. Apply the [winding test allowing zeros](Mixed-Winding.md#a-test-allowing-zeros)
multiplied by $\mathbf1_{\mathcal D}$. The error in replacing the
circulation by the same
[$\Gamma$ as in (8)](Mixed-Winding.md#cancellation-on-a-product-of-trees)
with the coefficients of (4) has assigned cost
$O(K^3\Lambda^3\rho l^{3/2})$ by the product estimate.
The error in (7) and this cost are both $O(l^{-3/4})$ since
$K=O(l)$ and $\Lambda^3\rho=O(l^{-21/4})$.

For completeness the remaining estimates are as follows.

* On elementary steps the function $U$ is unchanged, so all the
  [tree cancellations](Mixed-Winding.md#cancellation-on-a-product-of-trees)
  hold. For arbitrary steps $|\Gamma|=O(1+K^3)$ by (4). A nonzero
  $\Gamma$ still requires two distinct slots changing on consecutive
  steps. Indeed all four products for a single slot vanish by disjoint
  supports, and $T$ is affine separately with no term using that slot
  on both sides. Two isolated steps reversing each other also give
  zero. The [bad-change assignments](Power-Log-Range.md#contributions-involving-bad-edges)
  therefore cost $O((1+K^3)\Lambda^2\rho)=o(1)$. Explicitly,
  adjacent bad changes cost $O(pB_*)$ before the size factor,
  a bad change with a distinct good one on a neighboring side costs
  $O(p^2 B_* K_*)$, and simultaneous such changes on the same side
  cost $O(\sqrt n\,p^2 B_*)$. Here $B_*$ adds the clipped bad counts on
  both sheets, of mean $O(\rho\sqrt n)$, and $K_*$ adds the two sums
  of square roots of good multiplicities, $O(\sqrt n)$ outside the
  exponentially small exception. The bounded phase error on edges
  with a bad change costs $O(\Lambda\rho)$.
* On the other squares, under $\mathcal D$, each projected walk is
  elementary and traces a tree by the [exclusion of an alternating
  square](Free-Squares.md#the-squares-with-nonzero-circulation).
  Indeed four alternating slot changes would come from alternating
  raw labels by closure and one change per good edge. A nonzero
  $\Gamma$ now has magnitude at most 24 and requires at most four
  differing slots at every corner, by the product-of-trees argument.
  By (7) here and the elementary-step congruence in the comparison,
  the remaining edge errors require a projected change and at most
  two differing slots.
* The [elementary-step counting proof](Power-Log-Range.md#the-elementary-steps)
  bounds the combined cost of these last squares and edges by
  $$
       O\left(\Lambda^2(\rho/\epsilon+K^4\theta^K)\right)+o(1),
       \qquad \theta=(1+\exp(-2l^{1/4}))/2 .
  $$
  In fact away from the exceptional corners in (3), each independent
  parity agrees with probability at most $\theta$. Even after fixing
  one or two witness slots the other slots are independent. The chance
  of at most four differences is $O(K^4\theta^K)$, and summing the
  square roots of the multiplicities for one or two distinct good
  labels costs $O(p K_*+p^2 K_*^2)$. Here $\theta^K=O(2^{-K})=O(\rho)$,
  and $\Lambda^2\rho/\epsilon=O(l^{-13/2})$, so this cost vanishes.

By (3) and the same parity estimate,
$\mathbb E[\mathbf1_{\mathcal D}|z|^2]=1-o(1)$. The winding test now
gives a contradiction, proving (1).

The cubic cost in $\Lambda$ comes from combining an error in
integrating one pair of changes with an activation from a second
sample. Even the near-collision term with (3) naturally costs
$\Lambda^2\rho/\epsilon$. To go further it would help to control the
designated errors on those particular pairs or improve the entropy
estimate on the small errors.
