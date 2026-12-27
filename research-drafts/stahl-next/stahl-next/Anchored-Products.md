# Products of two sampled edge readings at the first-moment rate

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Comparison and price](Centered-Comparison.md#the-price) · [Free squares](Free-Squares.md#setting-and-notation) · [Original product formula](Mixed-Lift.md#a-mixed-area-formula)

## Parameters and estimates

Use the [large-list setting](Power-Log-Range.md#uniform-estimates-for-large-lists).
On the free $n$-sets, $n\sim m$, there are $s$ designated labels per
point with total mean error $Q\le C\rho\sqrt n$ relative to signed point
indicators. The full distance on a swap is at most $2s+1$. Use
$$
 \rho=(\log m)^{-1/2},\qquad l=\log(1/\rho),\qquad
        1\le\Lambda\le \rho^{-1},\qquad p=\Lambda/\sqrt n .
$$
The remaining list has size $O(m^{3/4})$. Samples $H$ are independent
of the random matching and its uniform transversal $x$. A specified
label is sampled with probability at most $p$, two specified distinct
labels with probability at most $p^2$. The readings may depend on the
sampling randomness. Use the clipped bad count $B$ and truncation
$D=\lceil\sqrt n\rceil$ of the large-list argument.

For an array $w$ use
$$
           N_a(w)=\|\mathbb E_H |w|_2\|_{L^a},\qquad a\ge1,
$$
where the outside norm is over the matching and corner, also over an
independent uniform base corner $o$ on that same cube when used. The
inside norm is Euclidean over edges or squares. In products from two
independent samples, condition on the outside variables first.

Let $w$ be a bounded antisymmetric cochain, of magnitude at most one,
on patterns of sampled labels. An edge is active when the sampled
pattern changes, whether or not $w$ vanishes. Write $J$ for the vector
of activation indicators. Use the
[cutoff](Free-Squares.md#cutting-off-the-edge-field)
$w'_{xy}=\min(\lambda(x),\lambda(y))w_{xy}$.
We record the bounds with first and second norms separated.

* Off an event of exponentially small probability the conditional
  mean of the Euclidean norm of the good part of $J$ is $O(\Lambda)$.
  The bad part has $N_1=O(\Lambda\rho)$ and
  $N_2=O(\sqrt{\Lambda\rho})$. These follow from
  [the exchange array](Free-Squares.md#good-and-bad-edges):
  the good bound is $p$ times the sum of square roots of good
  multiplicities. For the bad bound the conditional expected count is
  at most $pB$ with $\mathbb E B=O(\rho\sqrt n)$. This remains true
  for the clipped count since $pD\ge1$.
* $N_1(w-w')=O(\Lambda\rho)$ and $N_2(w-w')=O(\Lambda\sqrt\rho)$.
  On good edges use $1-\lambda(x)+1/\sqrt n$ multiplying $J$,
  with $\Pr(\lambda<1)=O(\rho)$. On bad edges use $J$.
* There is an assignment of $dw'$ to the four corners with the
  following bounds on the arrays of assigned contributions, in
  absolute value:
  $$
  \begin{array}{c|cc}
                         &N_1&N_2\\ \hline
  C^{(0)}\text{ from the uncut circulation}
                          &O(\Lambda^2\rho)&O(\Lambda^2\sqrt\rho)\\
  C^{(1)}\text{ from variations of the cutoff}
                          &O(\Lambda\rho)&O(\Lambda\sqrt\rho).
  \end{array}                                                     \tag{1}
  $$
  Moreover **both incident edges at the assigned corner of a nonzero
  $C^{(0)}$ are active**. This follows directly from the
  [two assignment rules](Free-Squares.md#the-squares-with-nonzero-circulation):
  two adjacent bad changes, or a bad change next to a good change.
  Multiplication by the minimum cutoff preserves it. In detail the
  conditional bounds from [the estimates for large lists](Power-Log-Range.md#uniform-estimates-for-large-lists)
  are $O(\Lambda^2\lambda B/\sqrt n)$ for $C^{(0)}$ and
  $O(\Lambda(1+V)\mathbf1_{G\ne0})$ for $C^{(1)}$. Here $V$ is the
  normalized incoming minus outgoing discrepancy in absolute value,
  $G$ is the length of the downward cutoff differences, and
  $\mathbb E V^2+\Pr(G\ne0)=O(\rho)$. Thus the first norms follow
  by the count bound and
  $\mathbb E[(1+V)\mathbf1_{G\ne0}]\le
  \Pr(G\ne0)+\sqrt{\mathbb E V^2\Pr(G\ne0)}=O(\rho)$.
  The second norms follow by
  $\mathbb E(\lambda B/\sqrt n)^2=O(\rho)$ and the same estimates.
  The [natural corner bound](Free-Squares.md#a-bound-at-the-natural-corners)
  in its large-list version gives $N_2(dw')=O(\Lambda^2)$ when taking
  the circulation at every corner.

All the displayed bounds absorb exponentially small exceptions with
polynomial costs. In particular in a norm of order $O(l)$ a factor
polynomial in $n$ on a set of probability $\exp(-\Omega(\sqrt n))$
is negligible.

## An anchored potential

Put $D_i=(I-\operatorname{flip}_i)/2$, $\mathcal L=\sum_iD_i$.
For $w_i(x)=w(x,x^i)$ define
$$
   P_0=-\tfrac12\mathcal L^{-1}\sum_i D_i w'_i,\qquad
   P(x)=P_0(x)-P_0(o),\qquad R_w=\delta P-w,                      \tag{2}
$$
where $\delta_i P=P(x^i)-P(x)$ and the inverse is zero on constants.
Use the **same** $o$ for all the cochains and evaluate this same
function at $-x$ when reading the complementary sheet. Then
$$
          N_1(R_w)\ll\Lambda^2\rho l,\qquad
          N_2(R_w)\ll\Lambda^2\sqrt\rho\,l .                     \tag{3}
$$
Indeed split the noise integral for the residual at $1-\rho^2$ as in
[the mixed lift](Mixed-Lift.md#the-potential-and-its-integer-values).
For $a=1,2$ the final interval costs $O(\rho N_a(dw'))$ by a single
conditional Bessel estimate, and the rest costs
$O(l\sum_{j=0,1}N_a(C^{(j)}))$ by two such estimates.
The [directional identity](Free-Squares.md#a-directional-cofill-with-two-norms)
used there works for each norm separately. Add the cutoff error.

Decompose $P=P_g+P_b$ linearly using the good and bad parts of $w'$.
We need
$$
        N_h(P_g)\ll h^{3/2}\Lambda,\qquad
        N_2(P_b)\ll\sqrt{\Lambda\rho},\qquad h=\lceil l\rceil.    \tag{4}
$$
Here and below take $m$ large enough that $h\ge2$.
The second bound follows from (11) of the directional identity and
the activation bounds. For the first, the same operator from the edge
array to $P_0$ has norm $O(h^{3/2})$ in $N_h$. For precision, couple
two uniform corners $x,y$ at correlation $q$ and write
$\xi_i=(x_i y_i-q)/\sqrt{1-q^2}$. Conditional on $y$, for arbitrary
real $v_i$ we have
$$
 \left\|\sum_i \xi_i v_i\right\|_{L^h(x\mid y)}
          \le C\sqrt h\, (1-q^2)^{1/h-1/2}|v|_2 .
$$
Subtract independent copies by Jensen. The differences are symmetric
and have $h$-norm $O((1-q^2)^{1/h-1/2})$ since the unnormalized
differences have magnitude two with probability $(1-q^2)/2$.
Conditional on their magnitudes use the Rademacher moment bound
$C\sqrt h$ times the Euclidean norm (by the exponential moment of a
sign sum), then Minkowski for the sum of squares in $L^{h/2}$.
This proves the estimate.

Apply the conditional bound with $v_i=w'_i(y)$, restricted to the good
part. For the noise operator $Q_q$,
$$
 \sum_i D_i Q_q w'_i(x)=\frac{q}{\sqrt{1-q^2}}\,
             \mathbb E_{y\mid x}\sum_i \xi_i w'_i(y).
$$
Use Jensen in $y\mid x$, then at fixed $y$ move the sampling average
outside the $L^h(x\mid y)$ norm by Minkowski. Integrate in $dq/q$,
using $\int_0^1(1-q^2)^{1/h-1}dq=O(h)$. This proves (4) since
subtracting the evaluation at $o$ costs at most a factor two for
these norms.

## Two product estimates

For any array $Y$ of the second sample with
$N_1(Y)\le J_0\rho$, $N_2(Y)\le J_0\sqrt\rho$, the mean product
of $|P|$ and $|Y|_2$ at a common corner is
$$
                          O(\Lambda J_0\rho\,l^{3/2}).           \tag{5}
$$
Indeed interpolate the two bounds to get
$N_{h/(h-1)}(Y)\le J_0\rho^{1-1/h}\le eJ_0\rho$.
Use Hölder with (4) on $P_g$ and Cauchy–Schwarz on $P_b$.
Conditional independence applies also when the two readings use
opposite sheets. For arrays measured at one corner the two outside
arguments are then $x,-x$ with the same matching and base corner.

The mean product of $|R_w|_2$ and the activation norm of the other
sample is
$$
                            O(\Lambda^3\rho l).                  \tag{6}
$$
Use the conditional $O(\Lambda)$ bound on good activations and
$N_1(R_w)$, then the bad second norm and $N_2(R_w)$. The exponentially
small exception is absorbed by Cauchy–Schwarz against $N_2(R_w)$.
The same estimate holds with $w-w'$ in place of $R_w$.
These product estimates allow both cochains and all the scaled
differences of patterns used below to be real.

## Paying for the far corner

Let $a,b$ be two such cochains from independent samples, $P$ the
anchored potential of $a$, $b'$ the cutoff of $b$, and
$$
                   w(x,y)=\tfrac12(P(x)+P(y))\,b'(x,y).
$$
In either choice of sheets we have the following two conclusions.

1. $dw-\mathcal A(a,b)$ has an assignment of mean cost
   $O(\Lambda^3\rho l^{3/2})$ in the sense of the
   [mixed area formula](Mixed-Lift.md#a-mixed-area-formula).
2. The difference $2w_i-2P(x)b_i-a_ib_i$ has $N_1$ at most
   $O(\Lambda^3\rho l^{3/2})$.

For the second statement expand the difference as
$2P(x)(b'_i-b_i)+(R_a)_i b'_i+a_i(b'_i-b_i)$.
Use (5) on the first and (6) on the others. For the first statement,
write $\bar P$ for the average over a square. Then
$$
                  dw=\bar P\, db'+\mathcal A(\delta P,b'),\qquad
   \mathcal A(a,b)=\tfrac14\sum_{i\bmod 4}a_i(b_{i+1}-b_{i-1})
$$
where indices within this formula run over the oriented boundary.
The identity follows by subtracting $\bar P$ from each midpoint
average. Replacing the area by $\mathcal A(a,b)$ costs (6), assigning
products of consecutive edges to their common corner. In such
assignments the Euclidean norm over squares is bounded by the product
of the two incident Euclidean edge norms up to a constant, since the
two edges specify the square.

Use (1) to assign $db'$, reducing contributions of opposite signs on
each square until all contributions have the same sign. This cannot
increase any bound or introduce new support. Each remaining contribution
$D_v$ at a vertex $v$ satisfies $|D_v|\le |db'|$. The term $P(v)D_v$
costs (5) with $J_0=O(\Lambda^2)$. Number the edges around the square
starting at $v$ as $0,1,2,3$. Write $e_i=|(\delta P)_i-a_i|$.
By estimating the diagonal increment along **both** paths from $v$,
$$
          |\bar P-P(v)|\le C(1+e_0+e_3+\min(e_1,e_2)).
$$
The constant part times $|D_v|$ is paid by (1).
For $e_0,e_3$ there are two cases.

* If $D_v$ comes from $C^{(1)}$, charge the products at $v$ by
  $N_2(R_a)N_2(C^{(1)})\ll\Lambda^3\rho l$ using (1) and (3).
  The Euclidean norm of the product is bounded by the edge norm
  times the assigned square norm.
* If it comes from $C^{(0)}$, the contribution has bounded magnitude
  and **both** edges $0,3$ are active for the second sample. Thus
  $e_0|D_v|\ll e_0 J_3$ and $e_3|D_v|\ll e_3 J_0$, with $J_i$ here
  denoting activation on the indicated edge. Use (6).

Finally multiply $\min(e_1,e_2)$ by
$|D_v|\le\sum_{i=0}^3 |b'_i|$. Use $e_1$ against edges $0,2$,
and $e_2$ against edges $1,3$. All four products use distinct
consecutive edges, so (6) again suffices. An absolute majorant
split across corners gives an assignment by splitting the signed
term proportionally, using zero for a vanishing majorant.

This proves both conclusions. The natural square norm is needed
only inside the short final noise integral in (3). Multiplying that
norm directly by a potential error would lose the first-moment rate.
