# Width from a bounded number of switches

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Pair flag coincidence](Pair-Flags.md#the-diagonal-and-the-swap) · [Planar estimates](Palette-Waist.md)

## A discrete waist estimate

Write $Q_n=\{-1,1\}^n$ with Hamming distance. Fix an integer
$k\ge1$. Let $W_k$ be all words with at most $k$ sign changes
from one position to the next. Let $A\subseteq Q_n$ meet every
coordinatewise translate $\sigma W_k$. For uniform $x$ and
$0<u\le1$,
$$
       \Pr\{d(x,A)\le u\sqrt n\}
         \ge c_k\left(\frac{u^2}{\log(2/u)}\right)^k .         \tag{1}
$$
This applies in particular to a set that must be visited by the
vertices of every mod-two chain construction of the following
kind. Write $\tau$ for global negation. Begin with one vertex
$c_0$ and use cubical chains with
$\partial c_i=(1+\tau)c_{i-1}$ through dimension $k$. These
chains can always be chosen on just the vertices of $\sigma W_k$.

A consequence for the [corrected readings](Pair-Flags.md#complementary-inputs-without-opposite-labels),
with the two pair flag conditions and **without any symmetry of
the labels**, is
$$
  \Pr\{D(G(x),G(-x))\le8+4u\sqrt n\}
    \ge c\left(\frac{u^2}{\log(2/u)}\right)^5 .                 \tag{2}
$$
The constant is absolute and independent of the number of labels.
Indeed in the [diagonal proof](Pair-Flags.md#the-diagonal-and-the-swap)
one needs disjoint target cells only over the faces of $c_0$
through $c_5$. Every shared source vertex used in that proof
belongs to those faces. If all their vertices had distance
greater than eight between opposite readings, the same descending
argument would give a contradiction. The exact coincidence set
with threshold eight thus meets every translate of $W_5$. Its
$u\sqrt n$-neighborhood satisfies the threshold in (2), since
$G$ changes by at most two per flip.

## Chains with few switches

First take $\sigma$ identically positive. For $c_i$ sum over
all choices $I$ of $i$ free coordinates. On the face with these
free coordinates set each remaining sign at $a$ to
$(-1)^{|\{b\in I:b<a\}|}$. Every vertex of the face has at
most $i$ switches. For example, one can scan from left to right,
changing the prescribed sign once at each free coordinate.
Choose whether to write that coordinate just before or just
after making its change.

To see the boundary formula, fix $i-1$ free coordinates $J$
and look at the contributions from one extra free coordinate.
With $J$ kept free, these terms describe a path flipping all
remaining signs one at a time, in decreasing coordinate order.
The initial face is the summand of $c_{i-1}$ at $J$, and the
last face its negative. The intermediate terms cancel. If
$i>n$ the same formula holds with $c_i=0$, since the full
$n$-cell is invariant. Multiplying by $\sigma$ throughout
preserves the identity.

## Chaining the distances

Put $f(x)=d(x,A)$ and randomize $\sigma$ uniformly. For fixed
words $a,b$ differing in $h>0$ places,
$$
   \Pr\{|f(\sigma a)-f(\sigma b)|>v\}
                         \le 2\exp(-v^2/(2h)).                 \tag{3}
$$
Indeed condition on all signs outside those $h$ positions.
The difference has conditional mean zero by flipping the
remaining signs, and changing one sign alters it by at most
two. Apply the bounded differences inequality. It is important
here to use the scalar **distance to the set**. There is no
need to control a vector of readings at random pairs.

A word with $l\le k$ switches can be specified by its first
sign and $l$ prefix lengths in increasing order, reversing
all later signs at each indicated length. Allow repeated or
zero lengths when approximating this description. At level
$j\ge0$ round each length down to an integer multiple of
$h_j=\lceil n2^{-j}\rceil$. Write $a_j$ for the rounded word.
There are at most $C_k2^{jk}$ possibilities for $a_j$, and
$$
                 d(a_j,a_{j+1})\le 2kn2^{-j}.
$$
Indeed every length changes from its true value by less than
$n2^{-j}$ at level $j$. The words are exact from the first
level with $h_j=1$ onwards.

For all $j$ and all descriptions simultaneously, with probability
at least $1/2$,
$$
 |f(\sigma a_j)-f(\sigma a_{j+1})|
                  \le C'_k\sqrt{(j+1)n2^{-j}} .
$$
To check this take a union bound in (3) over at most
$C_k^2 2^{(2j+1)k}$ pairs at level $j$. The resulting geometric
sum is at most $1/2$ for a sufficiently large $C'_k$.
Summing the increments from level $J$ shows that the error of
**every** level-$J$ approximation is at most
$C''_k\sqrt{(J+1)n2^{-J}}$ on this event.

Take $J$ the least nonnegative integer such that
$C''_k\sqrt{(J+1)2^{-J}}\le u$. Then
$2^J\le C'''_k u^{-2}\log(2/u)$, by first noting
$J=O_k(\log(2/u))$ and then using minimality. Some word in
$\sigma W_k$ lies in $A$. Thus with probability at least
$1/2$ one of the $C_k 2^{Jk}$ translated approximating words
has distance at most $u\sqrt n$ from $A$. Each fixed translate
is uniform when $\sigma$ is random. A union bound proves (1).

## Mean costs on a paid restriction

Use the [paid matching setup](Pair-Flags.md#a-paid-part-of-a-matching)
with $t$ paid pairs. For a free corner $x$, let $g(x)$ be the
excess above $2st$ of the palette distance from the full
complement of $P(x)$ to the point reached by switching all its
paid pairs, taking the positive part. Then $g(x)\le t$.
The same endpoints comparison as there, making the paid
switches first, gives
$$
      \Delta\le D(G(x),G(-x))+g(x)+|E(x)\triangle E(-x)|.
$$
With $B=\mathbb E_x[g(x)+|E(x)\triangle E(-x)|]$, (2) implies
for every $0<u\le1$
$$
            \Delta \le 8+4u\sqrt n
                        + C B u^{-10}\log^5(2/u).                \tag{4}
$$
Indeed the mean of the nonnegative costs on the event of (2)
is at most $B$ divided by its probability. The estimate also
holds on averaging over any choices of such restrictions
with common $n$ and $\Delta$. In particular $B=o(\sqrt n)$
suffices for $\Delta_+=o(\sqrt n)$, and
$B=O(n^{1/2-\delta})$, $0<\delta\le1/2$, gives
$\Delta_+=O(n^{1/2-\delta/11}\log^{5/11}(2n))$.
