# Flipping a random subset of the active directions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Predictable paths](Predictable-Paths.md) · [Uniform mixed corners](Uniform-Corners.md) · [Moving errors](Free-Squares.md#incoming-and-outgoing-errors)

## A bound with interactions between tests

Fix a matching cube of $n$ pairs and a uniform transversal $X$.
For each $i$ give a bit $a_i(x)$ satisfying only
$a_i(x)=a_i(x^i)$. Define
$$
 A=\mathbb E\sum_i a_i(X),\qquad
 B=\mathbb E\sum_{j<i} a_j(X)|a_i(X)-a_i(X^j)|.
$$
Independently mark each direction with probability
$\theta\in[0,1]$. Take $Y$ by switching exactly the marked
directions with $a_i(X)=1$, **testing all of them at the
original state**. Let $K$ be the number of switches.

For any binary coloring of the middle Johnson layer the
expected least number of changes on a shortest path from
$X$ to $Y$ is at most
$$
   C\left(\sqrt{\theta A(1+\theta^2 B)\log(2n)}+\theta^2 B\right).
                                                                    \tag{1}
$$
Consequently if $f$ is a binary list at edge distance
at most $2s+1$, for an integer $s\ge0$, the same bound
holds for $\mathbb E(D(f(X),f(Y))-2sK)_+$. As usual one
can keep other points fixed. The bounds also hold with
the expectations in $A,B$ including an independent choice
of the matching and tests, by Cauchy–Schwarz.

In particular the tests may depend on all the other
coordinates with arbitrary cyclic dependencies. There is
no assumption that the mixed corners are uniform.

## Comparison with a sequence of bijections

Fix $0<p<1$, use independent Bernoulli coins $\xi_i$ of
parameter $p$ and let $\eta_i$ be the marks of parameter
$\theta$. Set $I_i=\eta_i a_i(X)$. The full vector $S$
of row choices uses $Y_i$ where $\xi_i=1$ and $X_i$
elsewhere, so it flips $X_i$ exactly if $I_i\xi_i=1$.

Construct an auxiliary vector by starting at $X$ and
visiting directions in order. At step $i$ let $U_i$
be the current state, put $J_i=\eta_i a_i(U_i)$ and flip
axis $i$ if $J_i\xi_i=1$. Write $T$ for the final state.
For any fixed marks and coins this is a sequence of
bijections, by invariance of each test on its own flip.
Thus all intermediate states are uniform given the marks
and coins, and $T$ is independent of those marks and coins.

Let $M=\sum_i|I_i-J_i|$ and $R$ be the set of differences
between $S$ and $T$. Telescoping the earlier flips and
using their uniform starting states gives
$$
 \begin{aligned}
  \mathbb E M
   &\le\sum_{j<i}\mathbb E\big[
        \eta_i\eta_j\xi_j a_j(U_j)|a_i(U_j)-a_i(U_j^j)|\big]
      =\theta^2p B,\\
  \mathbb E|R|&=p\,\mathbb E M,\qquad
  \mathbb E\sum_i |\xi_i-p|\,|I_i-J_i|
        =2p(1-p)\mathbb E M.                                   \tag{2}
 \end{aligned}
$$
In the last two identities, the discrepancy on axis $i$
is independent of its own coin.

## Paying for the difference in row choices

Use the [fixed-endpoint path integral](Predictable-Paths.md#the-integral-that-removes-the-random-subset-size).
For $K>0$ fix an empty pair $e$ among the switched ones,
for example the first, and otherwise take $e=1$. For a
full sign vector $z$ put $h_{ei}(z)$ equal to the color
of the row omitting $e$ and filling $i$, setting
$h_{ee}=0$. The numerator in the integral is the mean
absolute value of
$$
                       \sum_i I_i(\xi_i-p)h_{ei}(S).
$$
Replacing $I_i$ by $J_i$ costs at most the last bound
of (2). It remains to bound the absolute value with $J_i$,
although the row and the empty pair can depend on the coins.

Condition on $T$ and the marks. Read the coins in reverse
order, reconstructing the intermediate states. Each $J_i$
is known before $\xi_i$ is read, by the own-flip invariance.
Thus for any fixed pair $e'$, subset $R'$ and sign $\sigma$,
the product
$$
      \prod_i \big(1+\lambda\sigma J_i(\xi_i-p)
                                   h_{e'i}(T^{R'})\big)
$$
has expectation one for $0<\lambda\le 1/2$, where $T^{R'}$
denotes flipping $R'$. Average the products, using uniform
weights on $e'$ and $\sigma$ and subset weights
$$
                    w(R')=\frac{1}{(n+1)\binom n{|R'|}}.
$$
The mean has expected logarithm at most zero. Keep just
the term for the actual $e,R$ with the better sign. Its
negative log weight is at most $C(1+|R|)\log(2n)$.
Using $\log(1+u)\ge u-u^2$ for $|u|\le1/2$ yields
$$
   \mathbb E\left|\sum_i J_i(\xi_i-p)h_{ei}(S)\right|
    \le \frac{C(1+\theta^2 B)\log(2n)}{\lambda}
                    +\lambda p(1-p)\theta A .
$$
Here $\mathbb E\sum_i J_i=\theta A$ by uniformity. The
direct absolute sum is also at most $2p(1-p)\theta A$
in expectation. Optimizing as in the
[empty-pair estimate](Uniform-Corners.md#choosing-a-missing-pair)
bounds the left side by
$C\sqrt{(1+\theta^2 B)\log(2n)\,p(1-p)\theta A}$.
Add the error from (2) and integrate with weight
$1/(p(1-p))$. The first and last steps cost at most
$2\Pr(K>0)\le2\sqrt{\theta A}$, proving (1).

## Application to moving errors

Use $s$ designations at each point, disjoint across all points,
on the middle layer of $2n$ points in a palette at exchange distance at most
$2s+1$. Write $Q$ for the mean total number of errors
against the chosen signed point comparisons. For a uniform
matching let $t_i(x)$ be the number of errors owned in
pair $i$ changing on the $i$-edge. The tests
$$
                         a_i(x)=\mathbf1_{\{t_i(x)>0\}}
$$
satisfy
$$
                         A\le 2Q,\qquad B\ll 1+Q.               \tag{3}
$$
In particular if $Q=O(\sqrt n)$, using $\theta=n^{-1/4}$
in (1) gives
$$
        \mathbb E(D(f(X),f(Y))-2sK)_+
                      \ll n^{1/8}\sqrt{\log(2n)} .
$$
This samples from all bad directions at once. Even after
division by the sampling rate the estimate is a power
below $\sqrt n$.

For (3) let $v_{ij}(x)$ indicate that some error owned
in pair $i$ changes on direction $j$. As usual
$\mathbb E\sum_i t_i\le2Q$ by counting errors at both
ends, and $\sum_{i\ne j}v_{ij}\le1+t_j$. We have
$$
 |a_i(x)-a_i(x^j)|\le v_{ij}(x)+v_{ij}(x^i).
$$
The first term multiplied by $a_j$ and summed has mean
at most $4Q$. For the second term translate $x$ by $i$
and bound
$$
       a_j(x^i)v_{ij}(x)
       \le \big(a_j(x)+v_{ji}(x)+v_{ji}(x^j)\big)v_{ij}(x).
$$
Since $v_{ij}$ is invariant on flipping $j$, it remains
to bound the expected number of ordered mutual pairs
$v_{ij}v_{ji}=1$. Those with a bad direction cost $O(Q)$
by the same column bound. Those with both directions good
have expected number $O(1)$ by the
[hidden change array argument](Free-Squares.md#incoming-and-outgoing-errors).
This proves (3).
