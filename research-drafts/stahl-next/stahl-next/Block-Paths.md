# Adaptive choices on whole blocks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Predictable paths](Predictable-Paths.md#the-adaptive-path-theorem) · [Reversible motion](All-Reversible.md#the-law-of-the-motion)

## A block version of the path bound

Let $f$ be a sign vector on the middle Johnson layer with
Hamming distance at most $2s+1$ on each exchange, $s$
a nonnegative integer. Use the cube of any matching, holding
any other choices fixed. Read a uniform transversal $X$ in
blocks. At each turn choose a nonempty block of unread
coordinates, partition its sign cube into coordinate subcubes, and flip
all the free axes of the subcube containing the observed
block. A singleton subcube gives no switch. The choice of
block and partition may use all earlier observations and
an independent seed. Continue until all signs have been read.

Write $Y$ for the result and $K$ for the total number of
flips. Both endpoints are uniform. As in the predictable
path estimate,
$$
          \mathbb E (D(f(X),f(Y))-2sK)_+
               \le 2\Pr(K>0)+\pi\sqrt{\mathbb E K}.             \tag{1}
$$
In particular within a block one may inspect **all** its
signs to identify the edge of a prescribed partial matching
of its cube graph containing that vertex. Only the choice
of the partial matching must precede the observation.

Indeed conditional on the past the transformation on the
current block is a permutation. For the path argument
choose as empty pair the first free axis in the first
nonsingleton selected subcube, using any preset order
within blocks. Follow the
[coin calculation](Predictable-Paths.md#the-integral-that-removes-the-random-subset-size).
For fixed coins the map from $X$ to the full vector of row
choices is still a bijection. At any block the transformed
signs lie in the same subcube of its partition, so one
knows exactly which axes were eligible for the coin flips.
Thus decoding works block by block, and the empty pair
is known from the row vector alone since blocks before
the first nonsingleton were unchanged. At fixed row and
seed, reveal the coins in the decoding order. Membership
of every axis of the current block in the selected set
is known before its coins are read. This gives the same
martingale difference calculation and proves (1), applying
the path to the parity of the palette.

## A matching inequality for the conditional means

Use unnormalized Euclidean products on the sign vectors.
Run the block process, and at the start of a block of size
$k$ use the following two functions on $\{-1,1\}^k$.

* $G(u)$ is the conditional mean of $f$ given the past
  signs of $X$ and the current block $u$, minus the mean
  given just those past signs.
* $H(u)$ uses instead the past signs of $Y$ and the same
  block $u$, with the analogous subtraction.

The unread coordinates in these definitions are uniform.
For two neighboring block choices $u,v$ set
$$
 \gamma(u,v)=
      \tfrac14\langle G(u)-G(v),H(u)-H(v)\rangle-2s.
$$
Fix $\lambda>0$. At each step take a maximum-weight partial
matching $M$ of the block cube with edge weights
$\gamma(u,v)-\lambda$, allowing the empty matching and
omitting nonpositive edges. Use its edges and the
remaining singletons for the partition. Write $U$ for
a fresh uniform value of the block, conditional on the
past. Then
$$
 \mathbb E\sum_{\rm blocks}
 \left(\tfrac14\mathbb E_U\|G(U)-H(U)\|_2^2
       +\frac2{2^k}\sum_{uv\in M}(\gamma(u,v)-\lambda)\right)
                   \le 2+\frac{\pi^2}{4\lambda}.               \tag{2}
$$
The block sizes and identities may be chosen adaptively,
and all terms on the left are nonnegative. The inequality
uses the two pasts produced by the prescribed process.

For the proof, let $\sigma$ be the block involution exchanging
the ends of each matched edge. The changes of the two
conditional means are $G(U),H(\sigma U)$. For both endpoints
the conditional law of the unread bits is uniform, even
given the seed and the common observed history. Indeed the past
$Y$-blocks determine the past $X$-blocks given the seed, by
inverting the successive block permutations in order. The
remaining transformation is a permutation for each past. Orthogonality of successive martingale
differences therefore gives
$$
    4\mathbb E D(f(X),f(Y))
      =\mathbb E\sum_{\rm blocks}\mathbb E_U
                     \|G(U)-H(\sigma U)\|_2^2 .
$$
By expanding the square and interchanging $U,\sigma U$,
each inner mean equals
$$
     \mathbb E_U\|G(U)-H(U)\|_2^2+
     \mathbb E_U\langle G(U)-G(\sigma U),H(U)-H(\sigma U)\rangle .
$$
Subtract $(2s+\lambda)\mathbb E K$ after division by four.
The result is the left side of (2). Apply (1) and maximize
$\pi\sqrt z-\lambda z$ over $z\ge0$.

In the last block there is a useful integrality test.
A positive $\gamma$ is exactly one, and requires that the
two original edges, with the respective pasts of $X,Y$,
change exactly the same $2s+1$ labels in the same oriented
directions. Indeed the two vectors in the product divided
by two have entries in $\{-1,0,1\}$ and support of size at
most $2s+1$. Earlier conditional means need not have this
property.
