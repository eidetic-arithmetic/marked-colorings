# Twelve-sets and approximation by low degrees

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Price at rank eleven

On $KG(24,11)$ at fold $11q-r>0$, $0\le r<11$, and with arbitrary
nonnegative integral point weights of sum $W$, the marked price is
$$
                             24q-2r+W .
$$
More generally, on $KG(2k+2,k)$ with $k\ge2$ and demand $d+e(S)$,
$1\le d\le k$, the price is $W+2d+2$ if $k\le11$ or at most
**23 points** have positive weight.

This proof is independent of [the opposite-pair comparison](Twelve-Pairs.md#comparing-diagonals).
The [four-step estimate](Four-Exchanges.md#two-four-step-inequalities)
alone gives room for some higher-degree mass in the signs of the
individual names. But their sum must also have substantial correlation
with a particular sign concentrated on high degrees. We bound this
correlation one name at a time by approximating its nonlinear part
with a polynomial. The cost of the approximation is paid from the
squared norms on low levels of the **same** sign for all the names.

## A common sign

Suppose that the twelve-sets of 24 points carry complementary palettes
$P(X)$ with $N=24s+2d+1$ names, $s\ge0$ and $d\ge1$ integers, and
$$
                   |P(X)\cap P(Y)|\ge11s+d
$$
for Johnson neighbors $X,Y$. We show this is impossible. Use uniform
probability, and write
$$
 f_c(X)=2{\bf1}_{c\in P(X)}-1,\qquad H=\sum_c f_c,\qquad
 h=\operatorname{sgn} H,\qquad R=H-h .
$$
All these functions are antipodal, $H$ is odd-valued and $R=h|R|$.
Write $p_i(f)$ for the disagreement probability of a sign $f$ at
Johnson distance $i$. The mean Hamming distance of palettes there is
$D_i=\sum_c p_i(f_c)$.

For neighbors, using both the intersection and the opposite
intersection as in [the rank nine argument](Twenty-Points.md#two-prices-for-a-displacement),
$$
 D(P(X),P(Y))\le 2s+{\bf1}_{h(X)\ne h(Y)}-\tfrac12|R(X)+R(Y)|.
$$
For endpoints at distance four take a shortest path minimizing the
number of changes of $h$. The sum of absolute values in the last term
is at least $|R(X)-R(Y)|$, by taking the alternating sum before the
absolute value. Denote the mean minimum number of changes by $G_4(h)$.

Let $P_j$ be orthogonal projection onto level $j$ of the slice,
and $b_i(j)$ the [distance multipliers](Twenty-Points.md#distance-averages-on-a-slice)
$(1-Q_j(i))/2$. Thus $p_i(f)=\sum_j b_i(j)\|P_jf\|_2^2$ and only
odd levels occur for antipodal functions. Put
$$
 g_j=\tfrac15+b_1(j)+\tfrac14 b_2(j)+\tfrac14 b_3(j)+\tfrac5{16}b_4(j).
$$
Direct substitution at $m=12,n=24$ gives

| $j$ | $g_j$ | $b_4(j)-1/3$ |
|---:|---:|---:|
| 1 | $59/120$ | $0$ |
| 3 | $8419/10560$ | $28/165$ |
| 5 | $45119/47520$ | $551/3267$ |
| 7 | $72847/69696$ | $901/5445$ |
| 9 | $548/495$ | $911/5445$ |
| 11 | $21667/19008$ | $247/1485$ |

For $t>0$ let $u={\bf1}_{R\ge t}-{\bf1}_{R\le-t}$. On a uniform
distance-four pair,
$$
 \tfrac12\mathbb E|u(X)-u(Y)|\ge\tfrac14\mathbb E(u(X)-u(Y))^2
      =\sum_j b_4(j)\|P_ju\|_2^2\ge\tfrac13\mathbb E u^2 .
$$
Integrating over $t$ gives the same bound with $|R(X)-R(Y)|$
on the left and $|R|$ on the right. Put $\alpha_j=\|P_jh\|_2^2$,
$\alpha=\alpha_1$. Thus by the second [four-step inequality](Four-Exchanges.md#two-four-step-inequalities),
$$
 D_4\le 8s+G_4(h)-\tfrac13\mathbb E|R|
        \le 8s+\sum_j g_j\alpha_j-\tfrac13\mathbb E|R|.
$$
On the other hand, with $w(f)=\|f-P_1f\|_2^2$ and $T=\sum_c w(f_c)$,
$$
 D_4\ge N/3+\tfrac{901}{5445}T\ge 8s+1+\tfrac{901}{5445}T.
$$
Put $C=g_{11}-1=2659/19008$, $\kappa=901/(5445C)$ and
$\gamma_j=(g_{11}-g_j)/C$. We have proved
$$
            \kappa T+\sum_j\gamma_j\alpha_j
                    +\tfrac1{3C}\mathbb E|R|\le1.                 \tag{1}
$$

## Paying for all the correlations

Level one has dimension 23, and by symmetry the sum of squares of
an orthonormal basis is constant, hence 23. Consequently
$\|P_1h\|_\infty\le\sqrt{23\alpha}$. Summing the correlations
needed from the names gives
$$
 \begin{aligned}
 \sum_c\langle f_c-P_1 f_c,h\rangle
  &=\langle H,h-P_1h\rangle\\
  &\ge1-\alpha-(\sqrt{23\alpha}-1)_+\mathbb E|R|.
 \end{aligned}                                                     \tag{2}
$$
By (1), $\alpha\le1/\gamma_1<0.216$ and $\mathbb E|R|\le3C<0.42$.
The coefficient of $\mathbb E|R|$ in the subtraction is less than
$1.24<1/(3C)$. In particular (2) is positive, so $T>0$.

The next sections establish the following estimate for **any**
antipodal signs $f,h$ on this slice. Set $K=1.172$,
$(\beta_1,\beta_3,\beta_5,\beta_7)=(4.30,2.90,1.62,0.80)$ and
$\beta_9=\beta_{11}=0$. All decimals are exact.
$$
 \langle f-P_1f,h\rangle
            \le K w(f)\left(1+\sum_j\beta_j\alpha_j\right).       \tag{3}
$$
To see that this suffices put $b=\sum\gamma_j\alpha_j-\alpha$,
so $0\le b<1$ by the table, (1) and $T>0$. Take $a=0.09$.
The table gives $K<\kappa(1-a^2)$ and
$\beta_j\le\frac{1+a}{1-a}(\gamma_j-{\bf1}_{j=1})$. Hence
$$
 K\left(1+\sum_j\beta_j\alpha_j\right)
    <\kappa\big(1-a^2+(1+a)^2 b\big)\le\frac{\kappa}{1-b}.
$$
The last comparison reduces to $(a-(1+a)b)^2\ge0$. Summing (3)
now bounds the left side of (2) strictly below
$$
 \frac{\kappa T}{1-b}\le
  1-\frac{\alpha+\mathbb E|R|/(3C)}{1-b}
       \le 1-\alpha-\tfrac1{3C}\mathbb E|R|,
$$
a contradiction.

## Close to a signed coordinate

Write $\epsilon_i(X)=2{\bf1}_{i\in X}-1$,
$g=P_1 f=\sum_i u_i\epsilon_i$ with $\sum u_i=0$, and $w=w(f)$.
Since $\langle\epsilon_i,\epsilon_l\rangle=-1/23$ for $i\ne l$,
$$
 u_i=\tfrac{23}{24}\langle f,\epsilon_i\rangle,\qquad
 \|g\|_2^2=\tfrac{24}{23}\sum u_i^2 .
$$
Let $\epsilon$ be a nearest signed coordinate to $f$, and
$\delta=\Pr(f\ne\epsilon)=(1-\max_i|\langle f,\epsilon_i\rangle|)/2$.

Every level-one form $\ell$ satisfies
$\mathbb E\ell^4\le3(\mathbb E\ell^2)^2$. Indeed the expectations
of the products of two and four distinct coordinates are
$r_2=-1/23$ and $r_4=3/(23\cdot21)$, by multiplying
$\sum\epsilon_i=0$ by one or three coordinates. If the coefficients
sum to zero, with power sums $S_j$, expansion gives
$$
 \mathbb E\ell^4=(3-6r_2+3r_4)S_2^2+(-2+8r_2-6r_4)S_4
   \le3(1-r_2)^2S_2^2 ,
$$
using $S_4\ge S_2^2/24$.

Apply this to $\ell=g-\epsilon=P_1(f-\epsilon)$. We have
$\|\ell\|_2^2=4\delta-w=\langle f-\epsilon,\ell\rangle$.
Hölder bounds the inner product by
$2\delta^{3/4}3^{1/4}\|\ell\|_2$, and the level-one supremum
bound gives $2\delta\sqrt{23}\|\ell\|_2$. Therefore
$$
             4\delta-w\le\min(4\sqrt3\,\delta^{3/2},92\delta^2).
                                                                    \tag{4}
$$
If $\delta=0$ then (3) holds trivially. For $0<\delta\le1/20$,
$w\ge4\delta(1-\sqrt{3\delta})>0$ and
$$
 \langle f-g,h\rangle\le2\delta+\sqrt{(4\delta-w)\alpha}
 \le2\delta+\frac{4\delta-w}{4K\beta_1w}+K\beta_1 w\alpha .
$$
The first two terms on the right sum to at most $Kw$. For
$\delta\le0.01$ use $w\ge3.3\delta$ and
$2+92/(4K\beta_1\cdot3.3)<3.3K$. Otherwise put $z=\sqrt{3\delta}$.
By (4) it suffices that
$$
     4K(1-z)-2-\frac{3}{4K\beta_1 z(1-z)}\ge0 ,
$$
which holds by concavity and substitution at $0.17$ and $0.39$.
This proves (3) in this range.

## Rounding and a necessary test

For the rest assume $\delta\ge1/20$. Round the $u_i$ to nearest
grid points of spacing $1/9$, using the **same uniform translation**
of the grid through one period. Denote the resulting linear form by
$U$. We distinguish expectations over this translation by a subscript.
For $\eta=0.025770$,
$$
 \mathbb E_{\rm grid}U=g,\qquad
 \mathbb E_{\rm grid}\|U-g\|_2^2\le\frac{24^2}{23\cdot12\cdot81}<\eta,
 \qquad \|U-g\|_2^2\le3\eta .                                     \tag{5}
$$
Indeed the individual errors are uniform on $[-1/18,1/18]$.
Subtracting their mean leaves the form unchanged and can only
decrease the sum of squares.

We describe the rounded forms up to permutations, addition of a
constant to the coefficients and simultaneous reversal of $U,f,h$.
Write $U=\sum k_i\epsilon_i/9$ with integer $k_i$ in increasing
order, allowing ties, and $S=\sum k_i\in[0,12]$. This is possible
by removing the grid translation and translating the integers
modulo a common shift, with a reversal if needed. We have
$$
 \begin{aligned}
 24\sum k_i^2-S^2&=23\cdot81\|U\|_2^2\le23\cdot81(1+\sqrt{3\eta})^2,\\
 A:=\max_i|24 k_i-S|
    &\le216\left(\tfrac{23}{24}(1-2\delta)+\tfrac19\right).
 \end{aligned}
$$
For the second inequality compare centered coefficients, allowing
$1/18$ for the rounding and another $1/18$ for the mean. Thus
$\sum k_i^2\le132$, $A\le210$, and $-8\le k_i\le9$.

Put $F=\mathbb E(1-|U|)^2$. The first [finite test](#integer-replay)
below is that for all these forms with $A\le128$ one has
$F\ge0.146$. In particular this holds for every rounding when
$\delta\ge1/4$. Since
$$
        M=\|f-U\|_2^2=w+\|U-g\|_2^2\ge F,
$$
averaging over the grid gives $w\ge0.146-\eta>0.12$ in this case.
For $1/20\le\delta\le1/4$, (4) already gives $w\ge0.12$ by
concavity of $4\delta(1-\sqrt{3\delta})$ and its endpoint values.
Consequently $M\ge L:=\max(0.12,F)$ in every remaining case.

One more necessary condition saves work in the second test.
As $U$ is linear and $\langle U,f\rangle\le\mathbb E|U|$,
$$
 \|U\|_2^2-\mathbb E|U|\le\langle U,U-g\rangle
                  \le \sqrt{3\eta}\|U\|_2 .                      \tag{6}
$$

## Polynomial estimate for a rounded form

Choose a signed coordinate $\epsilon$ attaining the maximum $A$
in absolute centered coefficient, with sign matching the coefficient.
Use the first coordinate and negative sign if the two extremes tie.
Write $x=U\epsilon$, $y=f\epsilon$, $z=h\epsilon$.
We know $\Pr(y=-1)\ge1/20$ for **every** signed coordinate.

For $0\le c\le K$ and $\lambda\ge0$, choose an odd integer
$p\in\{1,3,5,7\}$ and polynomials $q,r$ of degrees at most $p,p-2$
respectively, using $r=0$ when $p=1$. Put $p'=\max(1,p-2)$ and
$$
 \begin{aligned}
 \Delta(x)&=\max_{v=\pm1}
  \left\{|v-x-q(x)|-c(v-x)^2+\lambda({\bf1}_{v=-1}-1/20)\right\},\\
 B&=\mathbb E\left[
  q(x)^2/\beta_{p'}+
        (1/\beta_p-1/\beta_{p'})(q(x)-r(x))^2\right].
 \end{aligned}
$$
The second [finite test](#integer-replay) gives, for every enumerated
form satisfying (6), at least one choice with
$$
     \mathbb E\Delta(x)+\frac{B}{4K(L-\eta)}+K\eta\le(K-c)L .
                                                                    \tag{7}
$$

To see why this works, use $v=y$ and multiply the residual
$y-x-q(x)$ by the sign $z$. Taking expectations gives
$$
 \langle f-U,h\rangle\le cM+\mathbb E\Delta(x)+\langle\epsilon q(x),h\rangle .
$$
The antipodal function $Q=\epsilon q(x)$ has degree at most $p$.
Indeed $\epsilon x^i$ equals $U^i$ for odd $i$ and $\epsilon U^i$
for even $i$, and $p$ is odd. Thus $Q$ is in the span of containment
indicators of size at most $p$. Likewise $\epsilon r(x)$ has degree
at most $p-2$. As the positive $\beta_j$ are decreasing,
$$
 \sum_{j\le p,\ j\ {\rm odd}}\frac{\|P_j Q\|_2^2}{\beta_j}
  \le\frac{\|Q\|_2^2}{\beta_{p'}}
     +\left(\frac1{\beta_p}-\frac1{\beta_{p'}}\right)
         \|Q-\epsilon r(x)\|_2^2=B .
$$
Weighted Cauchy and the elementary product inequality give
$$
 \langle Q,h\rangle\le
       \frac{B}{4K(L-\eta)}+K(L-\eta)\sum_j\beta_j\alpha_j .
$$
Use (7), $c\le K$ and $M\ge L$ to get
$$
       \langle f-U,h\rangle
        \le K(M-\eta)\left(1+\sum_j\beta_j\alpha_j\right).
$$
The estimate is invariant under the simultaneous reversal and
permutation used for this rounding. Average over the grid, using
(5) and $\mathbb E_{\rm grid} M\le w+\eta$. This proves (3).

## Integer replay

Use the [checker](twelve_approximation.cpp) and
[twenty rows of polynomials](twelve_approximation.txt) in this
directory.

```sh
g++ -O3 -std=c++17 twelve_approximation.cpp -o /tmp/twelve-approximation
leancap-run /tmp/twelve-approximation < twelve_approximation.txt
# 4451511 forms, 0 uncovered
```

Each row specifies $p$, then $c,\lambda$ in thousandths, then
the $p+1$ coefficients of $q$ and $p-1$ coefficients of $r$ in
millionths, in ascending degree. Only existence of a successful
row matters.

Enumerate the sorted vectors in the ranges above, pruning prefixes
by the range of possible sums and by Cauchy applied to the remaining
entries. Count subset sums by including or excluding the last entry
in each prefix. A twelve-subset of sum $u$ has $9U=t=2u-S$,
with $|t|\le\sqrt{24\cdot132}<57$ by Cauchy. This gives $F$ and
both sides of (6), checked by squaring when the left side is positive.
Test the $A\le128$ assertion **before** applying (6).

For a row needing the signed distribution of $x$, condition on the
underlying coordinate of $\epsilon$ being present. This leaves the
distribution unchanged by complementarity. If the coordinate has
coefficient $a/9$, count the subsets containing it by multiplying
the full subset enumerator by $yz^a/(1+yz^a)$, with $y$ recording
cardinality and $z$ recording sum. The alternating expansion through
degree twelve gives the required counts, which are doubled to keep
denominator $\binom{24}{12}$. When the two pointwise bounds are
even one can instead use the distribution of $|U|$ directly.

All evaluations at $t/9$ use integers with common denominator
$10^6\cdot9^7$. Round $\Delta$, $|q|$ and $|q-r|$ upward to
millionths, then round the resulting nonnegative integrand for $B$
upward to millionths as well. Round $L$ downward to millionths.
These roundings strengthen (7). Clear denominators to test it.
For size bounds, the coefficient magnitudes are at most $3.5$ and
$|x|\le56/9$, so $|q|,|q-r|<2\cdot10^6$. Even the sum of the
rounded penalty numerators over the slice multiplied by $10^{12}$
is below $2\cdot10^{37}$, within signed 128-bit arithmetic.

## From palettes to prices

A saving against $W+2d+2$ would give $W+2d+1$ names, padding if
necessary. Use [complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path).
At rank eleven these meet the intersection condition on neighbors
after equalizing the weights at $s$ with new stars. For $k>11$ and
support at most 23, first apply the [median component reduction](Nine-Routes.md#the-median-components-carry-actual-palettes)
with $t=12$. This preserves the required intersections before
equalizing. Either way the resulting budget is $24s+2d+1$, which
we have excluded. For $k<11$ apply [the earlier price theorem](Four-Exchanges.md#the-price).
The standard $d$-fold construction and stars give equality.
For the stated fold at rank eleven absorb $q-1$ into all weights
and take $d=11-r$.
