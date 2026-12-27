# The marked price after forbidding a perfect matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair the $2k+2$ ground points arbitrarily. Keep just the $k$-sets
taking **at most one point of each pair**, with disjointness as adjacency.
For $2\le k\le5$, every integer $d\ge1$ and nonnegative integer
point weights of total $W$, the price of $d+e(S)$ is at least
$$W+2d+2.$$
For $1\le d\le k$ this is exact. The usual Kneser upper bound
(descend from the natural $k$-fold coloring by two names at each step)
and the marked stars already work on all sets. In particular at fold
$kq-r$ for $0\le r<k$ the exact uniform price is $q(2k+2)-2r$:
use $d=k-r$ and put weight $q-1$ on every point.

At rank five the theorem needs just 192 of the 792 five-sets on
twelve points. It gives a second proof of [the twelve-point result](twelve.md)
without extremal family theorems, finite enumeration or a solver.
The lower bound below uses the incidence of edges of a cube and an
inequality for the degree-five Fourier projection of an odd sign function.

The [paired-flip proof](paired-steps.md#theorem) now covers this
range using square diagonals. Together with [random faces](face-centering.md#theorem)
it treats all $k$ under either $k\le4d+1$ or
$2d+1\ge11(k+1)^{2/3}$. The quantitative Fourier estimates below
are used in the [sharp loss calculation](ten-losses.md#theorem).

## From a coloring to signs

Put $m=k+1$. A vertex $x$ of $\{-1,1\}^m$ chooses one point from
each pair. The retained sets are the edges of this cube: the common
choices of the endpoints, omitting the changing coordinate. Two such
sets are disjoint exactly when the first edge meets the antipodal image
of the second. Indeed the common fixed coordinates must all be opposite.

Suppose $b=W+2d+1$ colors suffice. For each color put sign $+1$
on all endpoints of its edges. No antipodal pair gets two positive
signs, so complete to an odd sign function $f_c$ by choosing one
positive endpoint in each still undecided antipodal pair. Write
$P(x)=\{c:f_c(x)=1\}$ and let $e(x)$ sum the weights of the choices
at $x$. Define
$$
 H(x)=\sum_c f_c(x)-(2e(x)-W)=2|P(x)|-2e(x)-2d-1 .
$$
This is odd under $x\mapsto-x$, is odd-integer-valued, and need
**not** take only the values $\pm1$. The subtracted function is
linear in $x$.

Write $x^i$ for $x$ with coordinate $i$ flipped, $T_i F(x)=(F(x)+F(x^i))/2$,
and $w_i$ for the total weight in pair $i$. Let $D_i(x)$ be the number
of colors changing sign on this edge. The intersection of the two
endpoint palettes has size
$(|P(x)|+|P(x^i)|-D_i(x))/2$ and must cover demand
$d+(e(x)+e(x^i)-w_i)/2$. Substitute $H$ and use the antipodal edge
as well to obtain
$$
 D_i(x)+|T_iH(x)|\le 1+w_i .
$$

Use uniform expectations. For a sign function let
$I(f)=\sum_i\Pr[f(x)\ne f(x^i)]$ be total influence. Summing the
last inequality and subtracting $b$ gives
$$
 \sum_c (I(f_c)-1)+J(H)\le m-2d-1\le m-3,
 \qquad J(H)=\sum_i\|T_iH\|_1. \tag{1}
$$

## Two cube inequalities

Write $P_j$ for orthogonal projection onto the span of the Walsh
monomials $\prod_{i\in A} x_i$ with $|A|=j$. These monomials form
an orthonormal basis. An odd function on at most six bits has only
levels 1, 3 and 5 (use zero for absent levels). Since $T_i$ kills
exactly the monomials using $i$, $\sum_i T_i$ has multiplier $m-j$
on level $j$, and $I(f)=\sum_j j\|P_j f\|_2^2$ for a sign function.

The two inequalities we need are
$$
 I(f)-1\ge 2\|P_5f\|_1, \tag{2}
$$
for every odd sign function on at most six bits, with equality only
for a signed coordinate, and
$$
 J(H)+2\|P_5H\|_1\ge m-3 \tag{3}
$$
for $3\le m\le6$ and every odd real function with $|H|\ge1$.

These already finish the proof. Since $P_5H=\sum_c P_5 f_c$, (2),
the triangle inequality and (3) force equality in (1) and in every
application of (2). Now $H$ is linear, so
$J(H)\ge\|\sum_i T_i H\|_1=(m-1)\|H\|_1\ge m-1$,
a contradiction.

## Proof of the sign inequality

Ignore extra coordinates to work on exactly six bits. Equivalently,
extend a function on fewer bits by making it independent of the added
bits. Let $a,b$ be the two vectors of conditional expectations of
$x f(x)$ on $\prod_i x_i=+1,-1$, respectively. The level-one
coefficients are $(a+b)/2$. The level-five coefficients in the order
of the omitted coordinate are $(a-b)/2$. Multiplication by the parity
monomial converts level five to level one without changing absolute
values. With $W_j=\|P_j f\|_2^2$ we have
$(I(f)-1)/2=1-W_1+W_5=1-a\cdot b$. Thus it suffices to show
$$
 a\cdot b+\tfrac12\mathbb E|(a-b)\cdot x|\le1. \tag{4}
$$

If one vector is a signed coordinate, say $a=\sigma e_i$, compare
$f$ on the other half to $\sigma x_i$. On either half the coordinate
functions are orthonormal. Thus $a-b$ is twice the conditional
expectation on the other half of $\sigma x_i x$ restricted by the
indicator of disagreement. If the conditional disagreement probability
is $p$, then $a\cdot b=1-2p$ and
$$
 \tfrac12\mathbb E|(a-b)\cdot x|
 \le p\,\mathbb E|x_1+\cdots+x_6|=15p/8.
$$
Here the expectation on the left uses a fresh uniform cube point.
This is strict in (4) unless $p=0$, when $f$ is the same signed
coordinate on both halves.

Otherwise each vector has squared norm at most $54/64$. To see this
for $a$, let $y_i=8|a_i|$, sorted decreasingly. On a parity half
the 32 vertices form 16 antipodal pairs. Oddness means $x f(x)$ is
constant on each pair, so the $y_i$ are integers. They all have
the same parity: any two coordinates differ on eight of the sixteen
representatives, so their signed sums differ by a multiple of four.
The first two $y_i$ sum to at most eight and the first four to at
most twelve. Indeed, take signs to align the corresponding coefficients
and use the mean absolute sum of two or four independent signs on
this half, respectively 1 and $3/2$.

* If $y_1=7$, the others are at most one. If $y_1=5$, at most two
  others can be three and the rest are at most one. If $y_1\le3$
  the claim is immediate.
* If $y_1=4$, three fours force the rest zero, and with at most two
  fours the remaining entries are at most two.
* If $y_1=6$, the sign function on this half differs from a signed
  coordinate on exactly two antipodal pairs. Orient their representatives
  to agree in that coordinate. They differ on at least two other
  coordinates, by parity. On each differing coordinate the two
  corrections cancel, so at most three of the remaining entries can
  be nonzero and each is at most two.

The omitted value eight would give a signed coordinate. This proves
the bound on both halves. With $t=\|a-b\|_2$, Cauchy–Schwarz now
bounds the left side of (4) by
$54/64-t^2/2+t/2\le54/64+1/8<1$.

## Proof of the residual inequality

First take $m=6$ and $h=\operatorname{sgn} H$. By self-adjointness
and the three Fourier multipliers,
$$
 J(H)+2\|P_5H\|_1
 \ge \langle H,(\sum_i T_i+2P_5)h\rangle
 =\mathbb E\big[|H|(3+2hP_1h)\big].
$$
The factor in parentheses is nonnegative pointwise. Indeed
$h(x)P_1h(x)=\mathbb E_y[h(x)h(y)\,x\cdot y]$.
The two points $y=\pm x$ contribute positively by oddness, so a
lower bound is $-15/8+2\cdot12/64=-3/2$.
Replace $|H|$ by one to get $3+2\|P_1h\|_2^2\ge3$.

For $m=3,4$ use $J(H)\ge J(h)=m-I(h)\ge m-3$.
Here $|T_iH|\ge|T_i h|$ since $|H|\ge1$.

For $m=5$ put $g(x)=(\prod_i x_i)H(x)$. It is even and
$\|P_5 H\|_1=|\mathbb E g|$, while $J(H)$ is the variation
$V(g)=\sum_i\mathbb E|g(x)-g(x^i)|/2$. Negate $g$ if needed so
$p=\Pr[g>0]\ge1/2$. Write $g=s+u-v$ with $s=\operatorname{sgn}g$
and $u,v$ the positive and negative parts of $g-s$. Variation adds
exactly across these layers, since each of $s,u,-v$ is nondecreasing
as a function of $g$. Evenness gives
$V(s)=I(s)\ge2(1-(2p-1)^2)$ by the Fourier formula.
Also $V(v)\ge2\mathbb E v$: for any positive threshold its superlevel
set is even of measure $a\le1/2$, so its indicator has variation at
least $4a(1-a)\ge2a$ by the same sign bound after dividing by two.
Integrate in the threshold. Therefore
$$
 V(g)+2|\mathbb E g|\ge 2(1-(2p-1)^2)+2(2p-1)\ge2 .
$$
This completes (3).

## Losses and forbidden pairs

The theorem still applies if every allowed loss is supported on sets
containing one of the pairs of a single matching. Complete a partial
matching arbitrarily. More generally a random perfect matching retains
a fixed $k$-set with probability $(k+1)2^k/\binom{2k+2}k$. At rank
five any four missing incidences have expected surviving count less
than one. A matching avoiding them proves the full price even then.
[Four losses on every matching](cube-loss.md#theorem) improves the
rank-five tolerance to sixteen arbitrary losses by tilting the spectral
inequality. It also allows three losses among the partial transversals
in addition to arbitrary losses on the forbidden sets.

[Five losses on every matching](five-losses.md#theorem) improves
this to twenty arbitrary losses, or four on the partial
transversals in addition to arbitrary losses on the forbidden sets.
