# A logarithmic gain with an explicit iterated logarithm loss

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Full range proof](Full-Log-Range.md) · [Adaptive moments](Adaptive-Slices.md#incoming-errors-and-tails)

## The result

Let $N$ binary labels on the $m$-sets of $2m$ points be
opposite at complements, with label distance at most $2s+1$
on every exchange, where $s$ is a nonnegative integer.
Uniformly in $s$,
$$
         (N-2ms)_+\ll
                 \frac{\sqrt m\,(\log\log m)^3}{\sqrt{\log m}}. \tag{1}
$$
Thus for nonnegative integer weights of total $W$, the
exact price at demand $d+e(S)$ on $KG(2k+2,k)$ is $W+2d+2$
for all sufficiently large $d\le k$ whenever
$$
                \min(k,\#\{i:e_i>0\})\le
                 c\, d^2\frac{\log d}{(\log\log d)^6}
$$
for an absolute $c>0$. This follows by
[the same price reduction](Full-Log-Range.md#the-theorem),
since a saving would give excess $2d+1$ in dimension
$2d+1\le m\le 1+\min(k,\#\{i:e_i>0\})$, impossible by
(1) for small enough $c$.

We track the logarithmic factors in the full range proof.
The noise scale in masking can be taken closer to $1/\log n$,
and the designated error moments hold through orders growing
as $\log\log n$.

## Moments at growing orders

Use the [adaptive restriction](Masked-Speeds.md#parameters-and-restriction)
through (1) there, with $n\sim m$ and
$$
           L=\log n,\qquad \rho=L^{-1/2},\qquad l=\log(1/\rho).
$$
Let $U$ be the number of designated errors. Then for
$b=\lfloor l/2\rfloor$ and sufficiently large $n$,
$$
                      \|U\|_b\le C b\rho\sqrt n.               \tag{2}
$$
Here are the uniformity details in
[the adaptive moment proof](Adaptive-Slices.md#incoming-errors-and-tails).
Use its (7)–(14) with error threshold $\eta=m^{-1/32}$
and mass at most $m^{1/2-1/64}$ above that threshold,
as ensured by the restriction. In particular
$\mathbb E U\ll\rho\sqrt n$.

First, the coarse inequality there at noise parameter $1/8$
gives for all $q\ge2$
$$
       \|U\|_q\le C_0\left(\sqrt{qn}+\|U\|_{1+9(q-1)/16}\right).
$$
Iterate for $O(\log q)$ steps down to exponent at most two.
The fixed second norm bound gives $\|U\|_q\ll q^{C_1}\sqrt n$
with absolute constants.

Take $a=2b$ in the weak moment recurrence there. Thus
$M(\alpha)$ is the largest mean of $U$ on an event of
probability $\alpha$, allowing fractional selection, and
$D=\sup_{0<\alpha\le1}\alpha^{1/a}M(\alpha)$. For
$\alpha\ge\exp(-L^{1/4})$ use noise parameter
$C_2\log(e/\alpha)/L$ with a sufficiently large absolute
$C_2$. This makes $\eta$ to the power of the parameter
at most $\alpha$. The moving probability $\theta$ is at
most $O(L^{-3/4})$, so
$2\theta+\theta^{1/a}\le1/2$ since $a\le(\log L)/2$.
By (12) there the overlap term divided by $\alpha$ is
$O(\rho\sqrt n)$, including the cost
$m^{1/2-1/64}/\alpha$ of the heavier labels. By (7) there
at exponent $2\log(e/\alpha)$ the cost term on this event
is $O(\rho\sqrt n\log(e/\alpha))$. Thus (11),(14) there give
$$
      (1-2\theta)\alpha^{1/a}M(\alpha)
             \le C_3 a\rho\sqrt n+\theta^{1/a} D,
$$
using $\sup_\alpha\alpha^{1/a}\log(e/\alpha)\ll a$.
For $\alpha<\exp(-L^{1/4})$ the coarse bound gives
$$
      \alpha^{1/a}M(\alpha)
        \le \alpha^{1/(2a)}\|U\|_{2a}
        \ll e^{-L^{1/4}/(2a)}(2a)^{C_1}\sqrt n=o(\rho\sqrt n).
$$
Absorbing proves $D\ll a\rho\sqrt n$. Integrate the decreasing
rearrangement bound $U^*(u)\le D u^{-1/a}$ at exponent $b=a/2$
to prove (2).

## Rates in the directional argument

Suppose $\Delta=N-2ms\ge 10\epsilon\sqrt n$ for arbitrarily
large $m$, taking the parameters
$$
 \begin{split}
 \epsilon&=\rho l^3,\qquad K=\lceil40l\rceil,\qquad
 \Lambda=K\log l/\epsilon,\qquad p=\Lambda/\sqrt n,\\
 t&=\rho^2 l^{5/4},\qquad v=1-t,\qquad h=\exp(-l^{9/8}).
 \end{split}
$$
In particular $\Lambda\rho=O(l^{-2}\log l)$. Use
[the grouped and masked list](Two-Thirds-Range.md#a-list-of-square-root-size).
All of its scale checks hold since $1/t\le L$, $h$ beats
every inverse power of $L$, and $\exp(-c'tL)$ beats every
power of $h$ for each fixed $c'>0$. Thus all negligible terms
of [the directional estimates](Directional-Residuals.md#setup)
remain negligible. Here and below this means $O_A(L^{-A})$
for every fixed $A$.

For convenience set $J=l^{5/4}$ so $\sqrt t=\rho\sqrt J$.
The [split residual](Directional-Residuals.md#the-split-residual)
bounds become
$$
 \begin{array}{ll}
 N_2(r_a)\ll\Lambda^2\rho^2\sqrt J,&
          N_2(Q_v|r_a|)\ \text{negligible},\\
 N_1(u_a)\ll\Lambda^2\rho^3 J,&
          N_2(u_a)\ll\Lambda^2\rho^2 J .
 \end{array}                                                     \tag{3}
$$
Indeed the short integral on the persistent class has factors
$t$ and $\sqrt t$ on the good and bad output components
respectively, multiplying $O(\Lambda^2\rho)$.
For two bad directions multiply $O(\Lambda^2\rho^2)$
and $O(\Lambda\rho)$ at first and second norms by $\sqrt t$.
All long integrals remain negligible. The strong sample
moment proof uses only polynomial factors in $L$ and
negligible terms, so it is unchanged.

In [the potential times circulation estimate](Full-Log-Range.md#a-potential-times-a-circulation),
the two lines of (6) there now cost at most
$$
                 O(\Lambda^3\rho^2 l^{3/2}),\qquad
                 O(\Lambda^3\rho)
$$
respectively. Indeed the good part of the potential costs
$O(\Lambda l^{3/2})$ at moment $\lceil l\rceil$, interpolation
costs a constant and $N_2(R_a)=O(\Lambda^2\rho^2 J)=o(1)$.
The residual times the bad activation on the opposite-corner
term costs $O(\Lambda^3\rho^3 J)$. The first line then gains
$\sqrt t$ and the second gains $t$ in the winding test.

For [the symmetric correction](Full-Log-Range.md#a-symmetric-correction-of-the-product)
a product of two residuals costs $O(\Lambda^4\rho^4 J^2)$.
This is $O(\Lambda^3\rho^3 J)$ since $\Lambda\rho J=o(1)$.
A residual times an activation on the same edge costs
$O(\Lambda^3\rho^3 J)$ by the bad activation norm and
negligible good-edge estimate. For the residual times the
potential use (3). The $u_a$ part costs
$O(\Lambda^3\rho^3 J l^{3/2})$ by the same interpolation
as there, and the $r_a$ part costs $O(\Lambda^3\rho^3 J)$
after its additional factor $\sqrt t$. Thus after the
coefficient sum, the combined mixed and phase correction
cost is
$$
         O(K^3\Lambda^3\rho^3 J l^{3/2})
                          =O(l^{-1/4}(\log l)^3)=o(1).
$$

In [the simultaneous phase calculation](Full-Log-Range.md#phases-and-the-final-count)
the maximum error (9) there costs $O(K^{7/2}\Lambda^2\rho^3 J)$
using (3) and the factor $\sqrt t$ on the non-elementary
indicator with first norm $O(\Lambda^2\rho^2)$. Substitution
of actual good activations therefore costs
$O(K^{9/2}\Lambda^3\rho^3 J)=O(l^{-1/4}(\log l)^3)=o(1)$.
Bad activations cost $O(\Lambda\rho)=o(1)$.

## Raw counts

For [the remaining terms](Full-Log-Range.md#remaining-raw-terms)
the non-tree contribution before the raw circulation factor
costs $O(\Lambda^2\rho^2\sqrt J)$ by (5) of the
[smoothing argument](Two-Thirds-Range.md#smoothing-inside-the-winding-test).
Two bad witnesses cost $O(\Lambda^2\rho^2)$. Both are
sufficient since
$$
        K^3\Lambda^2\rho^2\sqrt J=O(l^{-3/8}(\log l)^2)=o(1).
$$
For long steps take instead $T_0=\epsilon\sqrt n/l$.
Then $pT_0=K\log l/l$, so the same binomial tail factor
$\exp(-\Omega(K\log l))$ holds. For the upper tail of the
raw change count use (2), giving
$$
   \mathbb E\sum_{i\ {\rm bad}}d_i\mathbf1_{\{d_i>T_0\}}
          \le T_0^{1-b}(C_4 b\rho\sqrt n)^b
          \le \rho\sqrt n\,\exp(-\Omega(l\log l))
$$
since $T_0=\rho l^2\sqrt n$ and $b=\lfloor l/2\rfloor$.
This uses $d_i\le2(u_i(x)+u_i(x^i))$ on bad steps and
$\sum_i u_i=U$ as there. Thus the long-step cost is
$O(K^3\Lambda^2\rho\exp(-\Omega(l\log l)))=o(1)$.
The remaining short-tree and elementary costs in that proof
are still negligible or $o(1)$ since $\Lambda\le\rho^{-1}$
and $K\ge40l$. The same winding contradiction proves (1).
