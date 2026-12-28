# Variation of a signing and the parity test

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Uniform stability and rounding](Low-Signing-Costs.md) ·
[Degree balancing](Signing-Dichotomy.md) ·
[Fourth moments](Harmonic-Signings.md#fourth-moments-on-the-slice)

Use the uniform directed Johnson edge $X,Y$ on the middle layer of
$n=2m\ge6$ points. Write $e=X\triangle Y$,
$\delta_f=[f(X)\ne f(Y)]$, $I(f)=m\mathbb E\delta_f$, and
$V(f)=m\mathbb E\operatorname{Var}(\delta_f\mid e)$. The target
$h$ takes opposite signs on complements. We use the
[normalization](Signing-Costs.md#three-is-the-strict-threshold)
in which point functions attain minimum payment $1/m$ and prices are
$m$ times payments. In particular $\tau(h)$ is at most the number of
changes along any shortest path to a complement.

## A path for nearly deterministic exchanges

If $14V(h)<1$, there is **a geodesic to a complement** with at most
$$
          1+112\sqrt{2(I(h)+14V(h))}\,V(h)                          \tag{1}
$$
changes. When the expression is below three the path has exactly
one change, so $\tau(h)=1$. In particular this holds eventually if
$V(h)\sqrt{I(h)}\to0$, with no bound on $I(h)$.

Use [rounding on triangles](Low-Signing-Costs.md#almost-deterministic-pairs)
to find $A$ of size $a\le m$ such that
$g=h\,(-1)^{|X\cap A|}$ satisfies $I(g)\le14V(h)$. An antipodal
signing has variation at least one. Thus $a$ is odd. The variation
of the parity is $a(2m-a)/(2m-1)$, giving
$a/2\le I(h)+14V(h)$.

Write $a=2q+1$ and $2m-a=2p+1$. Let $U$ be the two central levels
$|X\cap A|=q,q+1$ and $P_U$ their combined density. They are the two
modes by the ratio of successive hypergeometric probabilities. The
variance of $|X\cap A|$ is at most $a/4$. By Chebyshev at least $3/4$
of the mass lies in at most $2\sqrt a+1$ central values, giving
$P_U\ge1/(2\sqrt a)$.

Choose a uniform pair across $A,\bar A$, then independent uniform
perfect matchings within the remaining parts. Start at a uniform
transversal and exchange the matched pairs in random order. This
geodesic stays in $U$, has one change of the parity, and uses $q$
internal $A$ exchanges, $p$ internal $\bar A$ exchanges and one cross
exchange. Each type, when present, is uniform on directed edges of
that type in $U$ by the transitive action of block permutations and
complementation.

For a uniform directed edge of the entire graph let $B$ and $C$
denote the events of staying in $U$ and making respectively an
internal $\bar A$ or a cross exchange. Their probabilities are
$$
     \Pr(B)=P_U p(p+1)/m^2,\qquad
     \Pr(C)=P_U(q+1)(p+1)/m^2 .
$$
Route each internal $A$ exchange through two edges of type $C$.
At the upper level first replace the departing point by a uniform
absent point of $\bar A$, then replace this temporary point by the
arrival. At the lower level first replace a uniform present point of
$\bar A$ by the arrival, then restore that point in place of the
departure. This is equivariant under the same group. Both edges
separately have the uniform conditional law given $C$.

Hence the expected number of changes of $g$ on the path is at most
$$
 p\Pr(\delta_g=1\mid B)+(2q+1)\Pr(\delta_g=1\mid C)
     \le (4m/P_U)\Pr(\delta_g=1)\le8\sqrt a\,I(g).
$$
Indeed the events are disjoint and $p+1\ge m/2$. Adding the one
parity change proves (1).

## A uniform numerical margin

For all $m\ge3$ one has
$$
   \tau(h)\le I(h)-10^{-6}V(h),\qquad
   I(h)\le3+10^{-9}\quad\Longrightarrow\quad\tau(h)<3 .              \tag{2}
$$

We give constants in [uniform stability](Low-Signing-Costs.md#uniform-stability).
Take an antipodal signing $f$ and write $L=\Pi_1 f=\sum a_i\chi_i$
in the point signs $\chi_i$, with $\sum a_i=0$. Set
$S=\sum a_i^2$, $T=\sum a_i^4$, $s=\|L\|_2^2=nS/(n-1)$. Then
$$
    \mathbb E L^4=\frac{3n(n-2)S^2-2n^2 T}{(n-1)(n-3)} .
$$
Indeed the terms with zero, two and four odd multiplicities have
coefficient sums $3S^2-2T$, $8T-6S^2$ and $3S^2-6T$. Multiply by
$1,-1/(n-1)$ and $3/((n-1)(n-3))$, respectively.

The random matching representation gives
$\mathbb E L^6\le15(2S)^3\le120$. By Cauchy–Schwarz and
$(|L|+1)(L^2+1)\le2(|L|^3+1)$,
$\mathbb E L^4\le1+24\|f-L\|_2$. If $S>0$,
$r=\max_i|\mathbb E f\chi_i|$ satisfies
$r^2\ge(n/(n-1))^2 T/S$. Substituting gives
$$
 r^2\ge \frac{3(n-2)}{2(n-1)}s-
           \frac{n(n-3)}{2(n-1)^2}\frac{\mathbb E L^4}{s}.
$$
At $s=\mathbb E L^4=1$ the right side is
$1-(n-2)/(n-1)^2\ge0.84$.

Suppose symmetric weights within $c=10^{-6}$ of one give each point
payment $1/m$ but $f$ pays strictly less. Then
$I(f)<1/(1-c)$. The normalized odd spectral gap from level one to
three is $2-3/m\ge1$. Thus $1-s<2\cdot10^{-6}$. The preceding
bounds give $r^2>0.82$, so the disagreement set with some signed
point has density $0<\alpha<0.1$. It is invariant under complement.
By the even gap its outgoing boundary is at least
$(4-2/m)\alpha(1-\alpha)/m\ge3\alpha/m$. Thus the weighted boundary
is at least $3(1-c)\alpha/m$. Twice its weighted share involving the
point is at most $2(1+c)\alpha/m$. Changing the point sign on this
set strictly increases payment, a contradiction.

Now $w=1-c(\delta_h-\mathbb E[\delta_h\mid e])$ preserves the point
prices and proves the first inequality of (2). If the second fails,
$V(h)\le10^{-3}$ and (1) gives a path with just one change.

The [integer check](signing_check.py) tests the moment identity on
100 instances for $3\le m\le7$. It enumerates the matching marginals
and both directed routing marginals for every odd $a\le m$ when
$3\le m\le6$.

## Separation from every point

The [dichotomy](Signing-Dichotomy.md#two-alternatives-above-the-price-threshold)
gives separation at a fixed scale, with a small-set alternative.
There is an unconditional version with a scale depending on $I(h)$.

First, a nonempty event of density $\alpha\le1/4$ with indicator $q$
satisfies
$$
        I(q)/\alpha\ \ge\ \log(1/(4\alpha))/\log 100 .                \tag{3}
$$
For the [harmonic representative](Harmonic-Signings.md#fourth-moments-on-the-slice)
of a polynomial $F$ of degree at most $J$, the independent-sign
$L^2$ norm is at most the slice $L^2$ norm. The density of the slice
relative to the cube has Fourier coefficient
$(-1)^l\binom ml/\binom{2m}{2l}$ on any $2l$ points, by expanding
$(1-t^2)^m$. Each such level contributes at most one to its squared
norm, since $\binom ml^2\le\binom{2m}{2l}$. Its projection through
degree $4J$ therefore has norm at most $\sqrt{2J+1}$. Pairing this
with $F^4$ and using the independent-sign eighth moment bound gives
$$
 \|F\|_4^2\le C_J\|F\|_2^2,\qquad C_J=(2J+1)^{1/4}7^J\le10^J
$$
on the slice. By duality,
$\|\Pi_{\le J}q\|_2^2\le C_J\alpha^{3/2}$. Set
$J=\lfloor\log(1/(4\alpha))/\log 100\rfloor$. Then $J<m$ since
$\alpha\ge 2^{-2m}$ and at least $\alpha/2$ of the squared norm
lies in higher levels. Use $I(q)=2m\langle q,(1-P)q\rangle$ and
$m(1-p_{J+1})\ge J+1$ to obtain (3).

Suppose $\tau(h)\ge3$. Fix $\beta$ in the range of the dichotomy,
and let $\kappa,B$ be its constants. For sufficiently large $m$
apply [point balancing](Signing-Dichotomy.md#equal-point-prices-on-a-dense-remaining-set)
to the entire graph. Its weights dominate
$t+\kappa[\delta_h=0]$, where $t=\beta/I(h)$. They give $h$ price
strictly below three, so some antipodal $f$ has price below one.
In particular
$$
       I(f)<I(h)/\beta,\qquad
       m\Pr(\delta_f=1,\ \delta_h=0)<1/\kappa .                     \tag{4}
$$
For *every* signed point the density $\alpha$ of its disagreement
set with $f$ satisfies
$$
              \alpha>\tfrac14\,100^{-4B I(h)/\beta}.                 \tag{5}
$$
Indeed $\alpha>0$ by the strict price reduction. The outgoing weighted
boundary is less than $2B\alpha/m$ by the local bound on point
payments. Hence its indicator $q$ satisfies
$I(q)<4B\alpha/t$, giving (5) by (3) or directly for $\alpha>1/4$.
In particular when $I(h)$ is bounded the witness has a fixed positive
separation with the full contraction factor.

## Keeping one direction fixed

Assume the peeling in the balancing proof stops after deleting just
one point $i$. Take any fixed $1<\beta<3$ and put
$$
 D_i(g)=m\mathbb E\delta_i\delta_g,\qquad x=D_i(h),\qquad
 t=\frac{\beta-x}{I(h)-x},\qquad \kappa=(1-\beta/3)/4 .
$$
We have $(\beta-1)/I(h)\le t\le\beta/3$. Give each exchange of
$i$ weight one. On the remaining pairs use
$t+\kappa[\delta_h=0]$. In conditional pair units the residual
demand of any $k\ne i$ is
$$
       (n-2)(1-t)-\kappa\sum_{j\ne i,k}s_{kj},
$$
where $s_{kj}$ is the fraction of agreements on that pair. The
demand is between $3\kappa(n-2)\ge2\kappa(n-1)$ and $n-1$.
Use the [fractional degree calculation](Signing-Dichotomy.md#a-fractional-degree-calculation)
on the remaining points. Its row condition holds by the stopping
rule. Add weights on agreements only. This pays exactly one for each
point and $\beta$ for $h$, in normalized units.

Writing $y=D_i(f)$ for a strictly cheaper antipodal witness, we get
$$
 y+t(I(f)-y)+\kappa m\Pr(\delta_f=1,\ \delta_h=0,\ i\notin e)<1 .
$$
In particular
$$
    I(f)-1<(1-y)\frac{I(h)-\beta}{\beta-x},\qquad
    I(f)<\frac{I(h)-x}{\beta-x}.
$$
The variation on agreements is at most $1+1/\kappa$. The proof of
(5) gives the bound $\alpha>\tfrac14\,100^{-4B/t}$ since the same
local estimate holds. If $y\ge x/\beta$ the first inequality yields
$I(f)< I(h)/\beta$. Thus any loss of this full factor forces the
variation *in the distinguished direction* to decrease by a larger
factor.

The witness in (4) or in this last calculation need not itself have
price at least three. Iteration would require an additional argument
relating the two signings.
