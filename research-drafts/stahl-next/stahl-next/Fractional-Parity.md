# The real sign inequality has a sharp exponent

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Write $I$ for total influence, $J(H)=\sum_i\|T_i H\|_1$.
The [square-root tests](Square-Root-Threshold.md#tests-for-one-sign)
give
$$
        J(H)+\sum_c a_c (I(f_c)-1)\ge m-C\sqrt m
$$
whenever $H=\sum_c a_c f_c$ is odd-integer-valued, the signs
$f_c$ are odd on $m$ bits and the coefficients $a_c$ are nonnegative
reals. This follows by applying the tests to each $f_c$ with its
coefficient. Even for $H$ equal to the parity character, the order
of the error cannot be improved in this generality.

Indeed let $m=2s+1$, $h(x)=\prod_i x_i$ and
$$
      f(x)=(-1)^s\operatorname{sgn}\sum_i x_i.
$$
The two signs agree at both endpoints of every edge active for $f$.
The choice of factor makes them agree on the two middle layers.
On each direction the probability of an active edge is
$$
                p=4^{-s}\binom{2s}s .
$$
Thus $\mathbb E fh=p$, by taking the inner product of $\partial_i f$
with $\partial_i h$ in any one direction. Indeed $h$ is supported
on the full Walsh set.

For each cube point $z$ use the sign $f_z(x)=h(z)f(zx)$, multiplying
coordinatewise. Then $\mathbb E_z f_z(x)=p h(x)$ and
$I(f_z)=mp$. Take all the coefficients equal to $1/(2^m p)$.
This represents $H=h$, and gives
$$
 J(H)+\sum_z a_z(I(f_z)-1)=m-1/p,
 \qquad 1/p\sim\sqrt{\pi m/2}.
$$
On every individual edge the total coefficient of the changing
signs is exactly one, so averaging over edges is unnecessary.

## Why exact alignment cannot work with integer multiplicities

Let any odd sign $h$ be the sum of $N$ odd signs, including repetitions.
If all summands agree with $h$ at both ends of every edge where
they change, then $N=1$.

Indeed on an edge at most one sign can change. The cube therefore
maps by membership bits into the graph of subsets of $[N]$ of
sizes $(N-1)/2$ and $(N+1)/2$, related by adding one element, with
stutters allowed. The graph is bipartite and has no four-cycle
since two distinct smaller sets have at most one common neighbor.
Thus every square boundary maps to a walk reducing to the empty walk
by deleting stutters and backtracks. This holds for every closed
walk in the cube, by commuting successive flips and deleting repeated
adjacent flips.

Take a walk to the opposite vertex and concatenate its antipode.
Its image must reduce to the empty walk. But if $P$ is the reduced
first half, the second half reduces to its pointwise complement.
They can cancel only if that complement equals $P$ in reverse order.
The middle vertex or edge of $P$ must then be fixed as a set by
complementation. A vertex cannot be fixed, and a set adjacent to
its complement requires $N=1$.

In particular, for $H=h$ and integer multiplicities, equality of the
total active mass with $|\partial_i h|$ on every edge would leave
only one summand. The example above is an obstruction for real
coefficients and leaves the integer price question open.
