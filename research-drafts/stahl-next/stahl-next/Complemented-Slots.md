# Comparing parities after common random complements

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Suppose $N$ binary labels on the middle slice of $2m$ points are
opposite at complements and every Johnson edge changes at most
$2s+1$ labels, for an integer $s\ge0$. Uniformly in $s$ we have
$$
  (N-2ms)_+=O\left(
   \frac{\sqrt m\,(\log\log m)^3}{(\log m)^{1/6}}\right).        \tag{1}
$$
Consequently on $KG(2k+2,k)$ there is an absolute $c>0$ such
that the exact price at demand $d+e(S)$ is
$2d+2+\sum_i e_i$ for arbitrary nonnegative integer weights and
all sufficiently large $d\le k$ satisfying
$$
      \min(k,\#\{i:e_i>0\})
           \le c\,d^2\frac{(\log d)^{1/3}}{(\log\log d)^6}.     \tag{2}
$$
The [price deduction](Power-Log-Range.md#the-bound) applies
unchanged. In particular we can take $d^2(\log d)^a$ for any
fixed $a<1/3$ for all sufficiently large $d$.

We refine the [parity comparison](Power-Log-Range.md).
Three estimates matter. Complementing each slot independently
gives a summable weight for each product of readings in the
comparison. A first moment bound on the potential error and
a higher moment bound on the potential itself let us charge a rare
event nearly at its probability. Finally, when an edge error
multiplies a square circulation, we can charge at **either endpoint
of that edge**. This gives a bound involving only the transverse
steps on the square.

## Sampling and expansion

Put
$$
  \rho=(\log m)^{-1/2},\quad l=\log(1/\rho),\quad
  \epsilon=\rho^{1/3}l^3,\qquad
  K=\left\lceil\log_2(\rho^{-2/3}l^2)\right\rceil .
$$
Suppose $\Delta=N-2ms\ge 2\epsilon\sqrt m$ along a sequence
$m\to\infty$. Use [the paid sampling and free slice](Power-Log-Range.md#the-choice-of-scales)
with this $\epsilon$. Its (3) gives $n\sim m$,
$M=|F|=O(m^{3/4})$,
$$
     Q=O(\rho\sqrt n),\qquad
     \Pr_x\{D_F(x,-x)<\epsilon\sqrt n\}=O(\rho/\epsilon).
                                                                  \tag{3}
$$
Here $Q$ is the mean count of designated errors on the free
slice, $-x$ denotes the complementary choice on this slice and
$F$ is the list of additional labels. The paid dimension is
$O(m^{3/4})$, so its square root remains $o(\rho\sqrt n)$ as
needed there.

Independently in each of $K$ slots, take a Bernoulli sample of
$F$, with each label included independently with probability
$$
        u_0=\frac{\log l}{\epsilon\sqrt n}.
$$
Read the parity in that slot, and complement this bit **at every
vertex** with probability $1/2$ by an independent coin per slot.
The two patterns being compared are the readings at $x,-x$.
Write
$$
       p=K u_0=\Lambda/\sqrt n,\qquad
       \Lambda=O(\rho^{-1/3}l^{-2}\log l).
$$
In any sublist, a specified raw label is sampled with probability
at most $p$ and events of sampling different raw labels are
independent.

Use the [integer comparison](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
with the expansion $1-A_i-B_i=(1-A_i)-B_i$ from the
[parity proof](Power-Log-Range.md#applying-the-winding-test).
Each term of the resulting $U$ is a signed product of two
readings $a,b$ from disjoint sublists. A reading takes the
difference of one distinguished bit or its complement and
requires a specified value at **both** ends of the step for
each of the other bits in its sublist. For each reading by itself
set it identically zero if some raw label was sampled in two
slots of **its own** sublist. This convention preserves independence
of the two readings. It will be immaterial when we restrict the
winding test to samples with no repeats anywhere.

If a reading has $h$ required bits, write $\omega=2^{-h}$,
using subscripts $a,b$ when necessary. Conditional on all sampled
subsets, the probability over the coins that all requirements
hold at a specified vertex is $\omega$. Thus when bounding the
norm of an array of charges, if all charges require this event at
the same vertex, any majorant independent of the coins gains a
factor $\omega$ upon averaging the norm. Also, if the vertex is
reached by a good edge changing a specified raw label $c$, its
pattern before complementing the bits is determined by $c$ and
the starting pattern. In particular the event is common to all
such edges from a fixed vertex. One may gain the same factor
after grouping by $c$.

## Two moments of the cofill error

Take a uniform matching and a uniform transversal $x$, and use
$\mathbb E$ for their joint average. For a field $Y$ involving
the sampled slots $H$, including their coins, put
$$
  \mathcal N_q(Y)=\left\|\mathbb E_H |Y(x)|_2\right\|_{L^q},
$$
where the inner Euclidean norm is over the entries of the field,
and the outer norm is over the matching and $x$. We use
[the free-square notation](Free-Squares.md#good-and-bad-edges)
with [the clipped counts](Power-Log-Range.md#uniform-estimates-for-large-lists).
In particular $B=\sum_{i\ {\rm bad}}d_i^*$ with $d_i^*$ the
number of changed labels of $F$ clipped at $\lceil\sqrt n\rceil$.
Write $K_0=\sum_c\sqrt{k_c}$ with $k_c$ the number of good
directions changing $c$. Recall
$$
 \begin{split}
   &\mathbb E B\lesssim\rho\sqrt n,\qquad
   K_0\lesssim\sqrt n\quad\text{off an exponentially small event},\\
   &\mathbb E V^2+\Pr(G\ne0)+\mathbb E(\lambda B/\sqrt n)^2
                   \lesssim \rho .                              \tag{4}
 \end{split}
$$
Here $\lambda$ is the cutoff, $G$ the norm of its decreases
and $V$ the normalized incoming discrepancy of that proof. All
uses of the exchange array below have polynomial bounds on
its exceptional event, so we omit exponentially small terms.

For any one reading $a$, let $a'$ be its cutoff and $C$ the
matrix of assigned contributions to $da'$ as in
[the directional cofill](Free-Squares.md#a-directional-cofill-with-two-norms).
We have
$$
\begin{array}{c|cc}
                    &\mathcal N_1&\mathcal N_2\\ \hline
 a-a' & O(\omega\Lambda\rho)&O(\omega\Lambda\sqrt\rho)\\
 C & O(\omega\Lambda^2\rho)&O(\omega\Lambda^{3/2}\sqrt\rho).
\end{array}                                                      \tag{5}
$$
Indeed, at $x$ the conditional mean norm of the good edge
readings is at most $\omega pK_0$. On bad edges it is at most
$\omega\min(pB,\sqrt{pB})$, by counting active edges and using
Jensen. We use the common event at $x$ before averaging over
the raw subsets in both estimates. On a good edge with nonzero
reading the cutoff is constant. Since $\Pr(\lambda<1)=O(\rho)$
these estimates prove the first line.

For the second line consider first a nonzero unweighted
circulation, to be multiplied by the minimum cutoff on the
square. As in [the square assignment](Free-Squares.md#the-squares-with-nonzero-circulation),
a step is active if the pattern on this sublist changes. There
are at least three active steps and some active bad step. Indeed
each active good step toggles just one slot in a retained
reading. An alternating square of slots on four good edges
would force an alternating square of two raw labels by closure,
impossible by the Johnson neighbor argument there. Adjacent
active steps must admit distinct slot witnesses, since an
immediate reversal would give zero circulation. In particular
the raw witnesses can be taken distinct.

Choose a step with nonzero reading. If bad, assign at a corner
shared with an active neighbor. If good with an active bad
neighbor, use their common corner. In both cases the requirements
hold at the assigned corner. Otherwise the opposite step is
active and bad. Choose an active connecting step, necessarily
good, and assign at its corner with that bad step. The
requirements now hold one good step away, along the good
direction of the assigned pair.

For bad-bad pairs, counting active bad directions at the assigned
corner $x$ costs $O(\omega pB)$. For bad-good pairs group by
the good label $c$. The requirements hold at $x$ or at its
good neighbor of type $c$, giving a factor at most $2\omega$.
Given that $c$ is sampled, the expected number of bad directions
with a distinct sampled witness is at most $pB$. This uses
independence across labels before restricting to retained
readings and $p\lceil\sqrt n\rceil\ge1$ in clipped entries.
For this group the number of squares is at most $k_c$ times
that count. Use both the count and its square root to majorize
the square root of the count, and Jensen for the latter bound.
Summing over $c$, the resulting conditional mean norm including
the cutoff is at most
$$
    C_0\omega\lambda(x)
          \left(pB+pK_0\min(pB,\sqrt{pB})\right).
$$
Use the first choice for the first moment and the second choice
for the second moment, together with (4).

Finally the additional terms from variation of the cutoff are
assigned at an endpoint of the nonzero reading itself. Thus
the [cutoff estimate](Free-Squares.md#cutting-off-the-edge-field)
gives a conditional bound
$O(\omega\Lambda(1+V)\mathbf1_{G\ne0})$ as in the proof of
(5) in [the parity estimate](Power-Log-Range.md#uniform-estimates-for-large-lists).
By (4) its first moment is $O(\omega\Lambda\rho)$ and its
second norm is $O(\omega\Lambda\sqrt\rho)$. This proves (5).

Let $P$ be the potential in
[the mixed lift](Mixed-Lift.md#the-potential-and-its-integer-values)
for $a$, including its normalizing constant. With
$R_i(x)=P(x^i)-P(x)-a_i(x)$ we get
$$
 \begin{split}
    \mathcal N_1(R)+\mathbb E\mathbb E_H\operatorname{dist}(P,\mathbb Z)
                 &\lesssim\omega\Lambda^2\rho l,\\
    \mathcal N_2(R)&\lesssim\omega\Lambda^{3/2}\sqrt\rho\,l.
 \end{split}                                                     \tag{6}
$$
In fact split the noise integral there at $1-\tau$ with
$\tau=\omega^2\rho^2$. For either moment the final interval
costs at most $O(\sqrt\tau\,\Lambda^2)$ by the natural
corner bound in (5) of
[the parity estimate](Power-Log-Range.md#uniform-estimates-for-large-lists),
which does not need any gain from the coins. The remaining
integral costs $O(\log(1/\tau))=O(l)$ times the corresponding
assigned norm in (5) here. The conditional Bessel argument
works for either moment as in (11) of
[the cofill](Free-Squares.md#a-directional-cofill-with-two-norms).
The distance assertion uses the first moment cube inequality
for $\exp(2\pi\mathrm i P)$ as in the mixed lift.

## Large moments of the potential

There are nonnegative functions $P_g,P_b$ of the matching and
vertex, majorizing the conditional mean in the sense
$\mathbb E_H|P|\le P_g+P_b$, with
$$
        \|P_g\|_{L^q}\lesssim q^{3/2}\omega\Lambda\quad(2\le q\le l),
       \qquad
        \|P_b\|_{L^2}\lesssim\omega\sqrt{\Lambda\rho}.            \tag{7}
$$
For the potential before normalization split its input $a'$
into good and bad edges. For the latter use the second norm
bound in (11) of the cofill and the bad edge estimate preceding
(5) here. For the former we detail the extension to $q\ge2$.
The conditional mean norm of the input is $O(\omega\Lambda)$
in $L^q$ by the good edge estimate and the exponential tail
in (4), even for $q=l$.

Use the noise representation in (11) of the cofill with
correlation $t\in(0,1)$ and standardized variables
$\xi_i=(x_i y_i-t)/\sqrt{1-t^2}$. For fixed $y$, fixed sample
and arbitrary scalars $u_i$,
$$
   \left\|\sum_i \xi_i u_i\right\|_{L^q(x\mid y)}
       \lesssim \sqrt q\,(1-t)^{1/q-1/2}|u|_2 .
$$
Indeed symmetrize by subtracting an independent copy of the
centered variables, which only increases this norm by Jensen.
The resulting differences are independent and symmetric, so
independent signs may be inserted. The sign sum bound is
$C\sqrt q$ times the Euclidean norm of the coefficients by
the usual subgaussian moment estimate. Take the $L^q$ norm
through this Euclidean norm by Minkowski, using
$\|\xi_i\|_{L^q(x\mid y)}\lesssim(1-t)^{1/q-1/2}$ from the
two possible values. Apply this to the input at $y$, moving
the sample average outside the conditional $L^q$ norm as in
(11) there. Integration costs at most
$$
      C\sqrt q\int_0^1
          (1-t)^{1/q-1/2}\frac{dt}{\sqrt{1-t^2}}
                  \le C q^{3/2}.
$$
This proves the good part of (7) before normalization. For
a fixed matching and sample the absolute normalizing shift
is at most a constant times the cube mean of the absolute
unnormalized potential. Indeed the unit phase obtained by
projecting the mean phase to the circle is within twice the
mean distance of the original phase to $1$ from $1$. Apply
the chord bound and use a shift in $[-1/2,1/2]$. Add the
corresponding cube means to the two majorants to finish (7).

In particular, for a field $Y$ independent of this sample with
$\mathcal N_1(Y)\le D_1$ and $\mathcal N_2(Y)\le D_2$ where
$1\le D_2/D_1\le \exp(O(l))$, we have
$$
 \mathbb E\mathbb E_{H,H'} |P|\,|Y|_2
       \lesssim \omega\left(\Lambda l^{3/2}D_1
                                 +\sqrt{\Lambda\rho}\,D_2\right).  \tag{8}
$$
Here independence means independent slot randomness, with
both fields allowed to depend on the matching and vertex.
Indeed interpolate the norm of $\mathbb E_{H'}|Y|_2$ at
$l/(l-1)$ to bound it by $D_1(D_2/D_1)^{2/l}=O(D_1)$.
Use Hölder in (7) with $q=l$ and Cauchy–Schwarz for $P_b$.

## Assigning a product to an endpoint

Use a second reading $b$ on independent slots, with weight
$\omega_b$. Either reading can be evaluated on the antipodal
sheet. We will use $B_b,V_b$ at the corresponding vertex for
$b$. If $R$ is an antisymmetric edge error independent of
these slots, we bound the cost of
$$
                  \sum_{e\text{ on a square}} |R_e|\,|db'|
$$
by assigning each summand to one of the two ends of $e$, or
splitting it between them. Here $db'$ is the full circulation
around that square. The bound is
$$
   O\left(
      \omega_b\Lambda\,\mathcal N_1(R)
       +\sqrt{\omega_b\Lambda\rho}\,\mathcal N_2(R)\right).       \tag{9}
$$

To see this, fix the edge $e$ of direction $i$ and call $j$
the transverse direction. Suppose a transverse edge is active
in the pattern on the sublist for $b$. Assign to its endpoint
$x$ on $e$. Whenever $db'\ne0$, some reading on the square
is nonzero, so the requirements hold at $x$ or $x^j$ if that
reading is on one of the two parallel edges. If instead the
nonzero reading is transverse, **choose this transverse edge**
for the assignment, so they hold at $x$ itself. Thus for
each $x$ the norm of these charges is bounded by a constant
times $|R(x)|_2$ times the norm over $j$ of indicators that
$j$ is active at $x$ and the requirements hold at $x$ or
$x^j$. For good $j$ the latter norm in conditional mean is
$O(\omega_b pK_0)$ by grouping by the good label as in (5).
For bad $j$ use Jensen with the probability bound
$2\omega_b p d_j^*$ separately for each $j$, giving
$O(\sqrt{\omega_b pB_b})$. Independence, (4) and
Cauchy–Schwarz give the stated cost.

Otherwise neither transverse edge is active. The two parallel
readings agree with opposite orientations. The cutoff is
the minimum of two endpoint values. Thus the absolute
circulation is at most the sum of the two absolute transverse
cutoff differences, times the absolute reading on $e$.
Assign these bounds at the respective ends of $e$. This
reading requires the specified bits at both ends. The norm
of all transverse cutoff differences at a vertex is
$O(1+V_b)$ by (6) and (14) of
[the free-square proof](Free-Squares.md#cutting-off-the-edge-field),
using $\lambda T/\sqrt n\le1$. Hence after averaging the
$b$ sample the cost is bounded at $x$ by
$C\omega_b(1+V_b)|R(x)|_2$. Use (4) again to get (9).
This argument uses no maximum over neighbors of $x$.

## Mixed costs

Use [the mixed area formula](Mixed-Lift.md#a-mixed-area-formula)
with the two independent readings $a,b$. For
$w(x,y)=(P(x)+P(y))b'(x,y)/2$, the combined cost of an assignment
for $dw-\mathcal A(a,b)$ and the mean edge norm of
$\operatorname{dist}(2w_i-a_i b_i,2\mathbb Z)$ is
$$
 O\left(
   \omega_a\omega_b\Lambda^3\rho\,l^{3/2}
      +(\omega_a\sqrt{\omega_b}+\sqrt{\omega_a}\omega_b)
                               \Lambda^2\rho\,l +\omega_b\Lambda\rho\right).     \tag{10}
$$
We verify each term of that formula.

* Replacing $\delta P$ by $a$ in the area or edge product
  costs at most a constant times the mean of $|R|_2|b'|_2$
  at a common corner. The good part of $b'$ has conditional
  mean norm $O(\omega_b\Lambda)$ off the exponential exception,
  and the bad part has second norm $O(\omega_b\sqrt{\Lambda\rho})$
  after conditional averaging. Use (6). The same calculation
  for $a$ times $b-b'$ uses (5), and is no larger. On the
  exceptional event use the second norm estimate for the
  independent factor against the polynomial bound on edge counts.
* In the edge congruence the cost of $P$ times $b-b'$ is
  bounded by (8) with the first line of (5). For distance
  of $P$ to the integers times $b$, use (6) against the
  conditional good bound, and the trivial distance $1/2$
  against the first moment $O(\omega_b\Lambda\rho)$ on bad
  edges. This gives the last term of (10).
* For $\bar P\,db'$, where $\bar P$ is the mean on the square,
  first cancel opposite assigned signs among contributions to
  $db'$ as in the mixed area proof. The remaining absolute sum
  on each square equals $|db'|$. At an assigned corner $v$,
  the term with $P(v)$ costs at most (8) using the second
  line of (5) for $b$. For the difference use
  $$
      |\bar P-P(v)|\le \sum_{e\text{ on square}}(|a_e|+|R_e|).
  $$
  For the part with $a_e$, on any fixed square the probability
  that some $a$ reading is nonzero is at most $4\omega_a$,
  by conditioning on the raw subsets. Using Jensen on the
  norm of the assigned charges over the $a$ sample therefore
  costs at most $O(\sqrt{\omega_a})$ times the first moment
  assigned bound for $b$ in (5). For the remaining part use
  the absolute sum $|db'|$ and (9) with (6).

## Summation and winding

In a product coming from terminal slot $u$ of the comparison
there are $u-2$ required bits in total. There are at most $K^2$
choices of differentiated slots. For each choice the remaining
nondistinguished slots are assigned to one or the other side,
with the terminal slot constrained to the first side if
undifferentiated. Thus summing over all products gives
$$
 \begin{aligned}
    \sum \omega_a\omega_b &\lesssim K^3,\\
    \sum (\omega_a\sqrt{\omega_b}+\sqrt{\omega_a}\omega_b)
        &\lesssim K^3 (1/2+1/\sqrt2)^K,\\
    \sum\omega_b &\lesssim K^3(3/2)^K .
 \end{aligned}
$$
These bounds follow by allowing both sides for every
undifferentiated slot and multiplying the sum of its two
possible weights. Consequently the total in (10) is $o(1)$.
Indeed $K^3\Lambda^3\rho\,l^{3/2}=O(l^{-3/2}(\log l)^3)$.
For the other terms use $1/2+1/\sqrt2<\sqrt2$ and $3/2<2$
with $2^K=O(\rho^{-2/3}l^2)$.

Use [the winding test and its edge field](Mixed-Winding.md#applying-the-comparison-to-the-two-complementary-patterns)
restricted to samples with no repeats anywhere. Its complement
has probability at most $M\binom K2 u_0^2=o(1)$. As in
[the parity proof](Power-Log-Range.md#applying-the-winding-test)
the costs (10) have been estimated before restriction. The
truncation of individual readings in case of internal repeats
has no effect on the restricted event.

We need one further bound on the unintegrated comparison.
On this event $|U|\lesssim K^3$ **even on arbitrary steps**.
Indeed fix the terminal slot and the two distinguished slots.
A remaining earlier slot $j$ contributes, after summing over
its two sides,
$$
       (1-A_j)\mathbf1_{A_j=A'_j}
                     -B_j\mathbf1_{B_j=B'_j}.
$$
This factor has absolute value at most one. The terminal
factor, if still present, also has absolute value at most
one, as do both differentiated factors. Summing over the
three fixed slots proves the bound, so the raw circulation
$\Gamma$ in (8) of [the comparison](Mixed-Winding.md#cancellation-on-a-product-of-trees)
has absolute value $O(1+K^3)$.
Thus the [bad-edge terms](Power-Log-Range.md#contributions-involving-bad-edges)
have total cost $O((1+K^3)\Lambda^2\rho)=o(1)$, using the same
three assignments there and the bounded edge phase error.

Finally [the elementary-step argument](Power-Log-Range.md#the-elementary-steps)
applies unchanged. Common complements preserve all pattern
agreements and slot changes. In that argument take
$\theta=(1+l^{-2})/2$ since the parity bias on pairs at
distance at least $\epsilon\sqrt n$ is at most
$\exp(-2u_0\epsilon\sqrt n)=l^{-2}$. Thus the total remaining
cost is at most
$$
  O\left(\Lambda^2(\rho/\epsilon + K^4\theta^K)\right)+o(1)
        =o(1).
$$
Indeed $\theta^K=O(2^{-K})$, and
$\Lambda^2 K^4 2^{-K}=O(l^{-2}(\log l)^2)$.
The mean squared modulus of the odd test function on the
restricted event tends to one by (3) and the same agreement
bound. This contradicts [the winding inequality](Mixed-Winding.md#a-test-allowing-zeros)
and proves (1).
