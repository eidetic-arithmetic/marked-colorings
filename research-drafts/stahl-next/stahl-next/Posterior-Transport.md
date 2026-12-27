# Transport by a posterior sweep and a truncated heat gradient

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Small error sets](Rare-Error-Entropy.md#classes-of-small-diameter) ·
[The weight-independent bound](Rare-Error-Walk.md#result)

## First three units with a bound on the number of names

Let $s$ be a nonnegative integer. Take $2sn+3$ binary
labels on the $n$-cube, opposite at antipodes, changing by
at most $2s+1$ on edges. Let $r$ be the first distance with
Hamming distance exceeding the baseline of $2s$ per step
by at least three. Then
$$
                     \boxed{r\ll n^{5/8}\log^{1/8}(2sn+3).}     \tag{1}
$$
The same holds on $J(2n,n)$ by using a matching cube, and
in [actual marked extensions](Opposite-Slices.md#two-distances)
after equalization. The estimate improves the
[two-thirds bound](Rare-Error-Walk.md#result) whenever
$\log(2sn+3)=o(n^{1/3})$.

We first treat any finite word of residual bits, under a
bound on the mean number of changes at short noise times.
The information cost depends on the log of the number of
bits. A version for additional information about the word
allows other encodings.

## Transport of a word

Write $U$ for uniform law on the $n$-cube, $X\sim U$ and
$Q_t$ for the heat operator flipping each coordinate
independently with probability $(1-e^{-t})/2$. For a sign
$f$ put $a_t(f)=\Pr(f(X)\ne f(X_t))$ under this noise.
Let $W(X)=(f_1(X),\ldots,f_N(X))$ be a word of signs.
Suppose $K\ge1$ and, with a fixed constant,
$$
                     \sum_j a_t(f_j)\ll 1+Kt
                         \qquad (0<t\le 1).                  \tag{2}
$$

Use Hamming cost for the transportation distance $W_1$.
For any discrete information $C$ about $X$ write
$$
          d(C)=\mathbb E_c W_1(\mathcal L(X\mid C=c),U)
$$
using the law of $C$ for the outer average. For
$2/K\le q\le1$, $0<\lambda\le1$, we will prove
$$
 d(C)\ll \frac K\lambda+
 \sqrt{n\left(K\lambda+\sqrt{K/q}+
                (1+Kq)\log(2N)+H(C\mid W)\right)} .            \tag{3}
$$
Here $H$ denotes entropy in nats, and $N\ge1$.
In place of the last two terms one can use
$H(C\mid Y)$ for the auxiliary word $Y$ constructed
below. The other terms have no dependence on $N$.

## A truncated gradient estimate

Write $D_i f(x)=(f(x)-f(x^i))/2$ where $x^i$ flips
coordinate $i$. Write $D$ for the vector of these operators.
We use two estimates for the heat operator. For $0<t\le1$,
$$
 \|D Q_t f(x)\|_2\ll t^{-1/2}\quad (|f|\le1),\qquad
 \mathbb E\|D Q_t h\|_2^2\ll t^{-1}\mathbb E h^2 .             \tag{4}
$$
The first follows from Bessel's inequality applied under
the noise from $x$ to the centered normalized bit signs.
Indeed for the multiplier signs $\xi_i$ of mean $\rho=e^{-t}$,
the coefficients $\mathbb E f(x\xi)(\xi_i-\rho)/
\sqrt{1-\rho^2}$ equal
$\sqrt{1-\rho^2}\,D_i Q_t f(x)/\rho$.
The second follows by Walsh expansion, since
$k e^{-2tk}\ll1/t$ at degree $k$.

For $0<2p\le q\le1$, let $F=Q_q f$ for one sign $f$. Then
$$
 \begin{aligned}
  \mathbb E\|D F\|_2^2 &\ll a_p(f)/p,\\
  \mathbb E\sum_{i:|D_i F|\le\lambda}|D_i F|^2
            &\ll a_p(f)\left(\frac{\lambda}p+
                                         \frac1{\sqrt{pq}}\right).
 \end{aligned}                                                 \tag{5}
$$
The first inequality holds also at $q=p$, by
$k e^{-2pk}\ll (1-e^{-pk})/p$ and
$2a_p(f)=\langle f,(1-Q_p)f\rangle$.

For the second, let $B_i=D_i F\,\mathbf1_{|D_iF|\le\lambda}$
and $R=\mathbb E\|B\|_2^2$. Let $g$ be $2Q_p f$ clipped to
$[-1,1]$. Then
$$
  \mathbb E(g-Q_p f)^2\ll a_p(f),\qquad
  \Pr(|g|<1)\ll a_p(f).
$$
Indeed $|g-Q_p f|\le1-|Q_p f|\le|f-Q_p f|$ and
$\mathbb E|f-Q_p f|=2a_p(f)$.
In $R=\langle B,D Q_{q-p} Q_p f\rangle$ replacing $Q_p f$
by $g$ costs $O(\sqrt{R a_p(f)/q})$ by (4).
By self-adjointness and commutation the remaining term is
$$
                          \langle Q_{q-p}B,Dg\rangle .
$$
Every entry of $Q_{q-p}B$ has magnitude at most $\lambda$.
Its vector norm is pointwise $O(1/\sqrt q)$ by (4)
applied at time $q$ before truncation and then averaging.

On edges where $|D_i g|=1$, use the entry bound and
$\mathbb E\|Dg\|_2^2\le4\mathbb E\|D Q_p f\|_2^2\ll a_p(f)/p$.
Every edge with $0<|D_i g|<1$ touches a point with $|g|<1$.
The product being summed is unchanged on reversing the edge,
since $B_i$ is odd under the flip of $i$ and $Q_{q-p}$
commutes with that flip. So its absolute contribution here
is bounded by
$$
          2\mathbb E\big[
           \mathbf1_{|g|<1}\|Q_{q-p}B\|_2\,\|Dg\|_2\big]
                                \ll a_p(f)/\sqrt{pq}
$$
by (4) and clipping. Absorbing half of $R$ in the
replacement cost proves (5).

## A posterior sweep

We now give the transport calculation independently of
the estimates on heat gradients. Let $F_j$ be arbitrary
functions on the cube with values in $[-1,1]$.
At input $X$ make the auxiliary signs $Y_j$ conditionally
independent with
$$
     \Pr(Y_j=1\mid X)=
            \cos^2\!\left(\frac\pi4(1-F_j(X))\right).
$$
Use fresh randomness, independent of $C$ given $X$.
Put $v_i(x)=\sum_j (D_i F_j(x))^2$.
Designate each input edge either large or small, with
the same designation at both ends. Then
$$
 \begin{split}
 d(C)\ll{}&\mathbb E\sum_{i:\,\mathrm{large}}\sqrt{v_i(X)}\\
 &+\sqrt{n\left(H(C\mid Y)+
             \mathbb E\sum_{i:\,\mathrm{small}} v_i(X)\right)}.
 \end{split}                                                   \tag{6}
$$

To see this, fix all input bits except $i$ and consider the
two conditional output laws $P_+,P_-$ from the two
settings of bit $i$. With equal prior chances the posterior
bias is
$$
              b(y)=\frac{P_+(y)-P_-(y)}{P_+(y)+P_-(y)}
$$
on their support. Under the equal mixture the mean square
of this bias is at most
$\sum_y(\sqrt{P_+(y)}-\sqrt{P_-(y)})^2$.
The last expression is at most the sum of the same
quantities on the individual bits, since the affinities
$\sum_y\sqrt{P_+(y)P_-(y)}$ multiply. On a bit the two
square-root probability vectors lie on a quarter circle
with angle difference $(\pi/2)|D_i F_j|$. Thus the mean
square of $b$ is $O(v_i)$.

Generate the desired joint law in the following order.
First generate $Y$ with its marginal law and a cube
state with law $\mathcal L(X\mid Y)$. Visit each input
coordinate exactly once in a fixed order. Replace that
bit by a fresh sample from its conditional law given $Y$
and all the other current bits. This preserves the state
law given $Y$ at every step. Call the final state $X$
and sample $C$ from its prescribed conditional law given
$X$. Thus the joint law of $X,Y,C$ is the required one.

At each replacement also write a bit $Z_i$, without using
it in subsequent state updates. At a small edge put $Z_i$
equal to the fresh sample. At a large edge couple the fresh
sample to a fair bit $Z_i$ with disagreement probability
$|b|/2$. Use these laws conditional on the entire previous
history and $Y$. Since bit $i$ will never be visited again,
the mean cost of coupling $Z$ to $X$ satisfies
$$
    \mathbb E d_H(X,Z)
        \ll \mathbb E\sum_{i:\,\mathrm{large}}\sqrt{v_i(X)} .
$$
Here we averaged the bound on the posterior bias, using
preservation of the joint law of the current state and $Y$.

Write $D_{\mathrm{KL}}$ for relative entropy. By the chain
rule, conditioning each new output bit on the previous
output bits and $Y$, and then bounding by the cost with
the entire previous history included, we get
$$
 \mathbb E_y D_{\mathrm{KL}}(\mathcal L(Z\mid Y=y)\|U)
        \ll \mathbb E\sum_{i:\,\mathrm{small}} v_i(X).
$$
Indeed the cost on a large edge is zero and that on a small
edge is at most $b^2$ by the chi-squared bound for a bit
against the uniform law. Including $C$ in the conditioning
of the left side increases it by $I(Z;C\mid Y)\le H(C\mid Y)$.

For a cube law $\nu$ we have
$W_1(\nu,U)\le\sqrt{n D_{\mathrm{KL}}(\nu\|U)/2}$.
For instance couple successive bits to fresh fair bits,
using Pinsker's inequality on each conditional law followed
by Cauchy–Schwarz and the chain rule. Apply this to $Z$
conditional on $C,Y$ and average. Together with the cost
from $X$ to $Z$ this proves (6), because the uniform
endpoint in this coupling is independent of $C,Y$.

## Combining the estimates

The following version allows separate parameters on
different bits. Take $F_j=Q_{q_j} f_j$ with
$0<2p_j\le q_j\le1$. Put $A_j=a_{p_j}(f_j)$.
Declare an edge large if some $|D_i F_j|>\lambda$.
On a large edge $\sqrt{v_i}\le v_i/\lambda$.
Using (5) on both parts of (6) gives
$$
 d(C)\ll
  \sum_j \frac{A_j}{p_j\lambda}
  +\sqrt{n\left(H(C\mid Y)+
       \sum_j A_j\left(\frac{\lambda}{p_j}
                       +\frac1{\sqrt{p_j q_j}}\right)\right)}.
                                                                    \tag{7}
$$
This estimate does not require (2).
For $u_j=\Pr(Y_j\ne f_j(X))$ we have
$u_j\ll a_{q_j}(f_j)$ by the quarter-circle rule and
$\mathbb E|f_j-F_j|=2a_{q_j}(f_j)$. Thus
$$
  H(C\mid Y)\le H(C\mid W)+\sum_j u_j\log(e/u_j) .             \tag{8}
$$
Use zero for a summand at zero. Indeed given $Y$ the
discrepancy bits recover $W$ and their joint entropy is
at most the sum of their binary entropies.
With $p_j=1/K$, $q_j=q$ and (2), the sum in (8) is
$O((1+Kq)\log(2N))$, by concavity or Jensen's inequality.
Also $\sum_j A_j\ll1$. This proves (3).

## Applying transport to the assignment

Take the [uniform error sets](Rare-Error-Entropy.md#classes-of-small-diameter),
with $n/r\le K\ll n/r$. For the word $W$ use every retained
name's error bit relative to the prescribed coordinate,
and the actual readings of all remaining names, all
written as signs. Thus $N=2sn+3$. As in the
[noise estimate for errors](Rare-Error-Walk.md#one-rare-error-at-a-uniform-observation),
for two corners the full word distance is the excess
plus twice the number of differing errors on moving
directions, plus the moving shortage. The extra readings
are included here. For noise with bit flip probability
$u$, the expectation of the excess is at most $2+4Ku$
by splitting paths into distances below $r$. Each endpoint
has at most $K$ errors, and the total shortage is at most
$K$. Consequently the expected word distance is at most
$2+9Ku$. This proves (2).

As in the [small diameter argument](Rare-Error-Entropy.md#classes-of-small-diameter),
each class of $W$ has diameter at most $n-r$, since
equal words have nonpositive excess. Its conditional law
and the opposite law therefore have transportation distance
at least $r$. Each has the same distance to uniform, so
$d(W)\ge r/2$.

Write $L=\log(2N)$. If $L>K/8$ then $L\gg n^{1/3}$
by $K\ge n/r$ and the [weight-independent bound](Rare-Error-Walk.md#result).
That bound then implies (1). Otherwise set
$$
                   q=K^{-1/3}L^{-2/3},\qquad
                   \lambda=K^{-1/3}.
$$
Here $L\ge1$ and $2/K\le q\le1$.
Taking $C=W$ in (3) gives
$$
                       r\ll K^{4/3}+\sqrt n\, K^{1/3}L^{1/6}.
$$
If the first term dominates then $r\ll n^{4/7}$.
Otherwise $r\ll n^{5/8}L^{1/8}$ by $K\ll n/r$.
This proves (1).
