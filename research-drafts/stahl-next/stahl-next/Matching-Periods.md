# The least matching period in every rank

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Take $k\ge1$ and put $m=k+1$. For perfect matchings on $2m$
points, a $k$-set survives if it contains no matched pair.
Let $N_k(h)$ be the minimum size of a multiset of $k$-sets with
at least $h$ survivors on every matching. Each occurrence
survives a fraction $m2^k/\binom{2m}k$ of the matchings.
The nonnegative excess
$$
              m2^k N_k(h)-\binom{2m}k h
$$
has least eventual period
$$
 p_k=\begin{cases}
       2^k & k+2\text{ is a power of two},\\
       2^{k-1} & \text{otherwise}.
     \end{cases}
$$
The same $p_k$ generates the group of **constant matching counts
with signed integral site multiplicities**. Thus it is also the
greatest common divisor of the constant counts with nonnegative
multiplicities. Every sufficiently large multiple is realized
with nonnegative multiplicities.

The [signed covering principle](Witt-Period.md#a-general-principle-for-covering-with-repetitions)
reduces all assertions to computing this group. Indeed the
matching matrix has constant positive row and column sums.
The proof uses a local operation recovering a middle-layer
function, followed by a signed majority construction.

## Recovering the middle layer by disjoint switches

For a real function $f$ on the $m$-sets let the sum on a
perfect matching be its sum over all $2^m$ transversals, sets
selecting one end of each pair. Then
$$
  \text{the matching sums are constant}\quad\Longleftrightarrow\quad
                f(X)+f(X^c)\text{ is constant}.
$$
In fact the even part of $f$ is determined by the matching sums.

Fix a matching and give its two ends in each direction signs
$+1,-1$. For any two directions there are two ways to re-pair
their four points across the two directions. Subtract their
transversal indicators, ordering the alternatives so that
selecting two positive ends gives $+1$. On original transversals
this gives the product of the two selected signs. It vanishes
on all other selections of the four points. In particular both
alternatives accept taking both ends of one original pair alone.

For any nonempty even set of directions, split it into pairs of
directions. Multiply these differences and retain the original
transversal conditions elsewhere. Summing against $f$ gives
the Walsh sum for the chosen directions on the original cube.
Its expansion is an alternating sum of matching sums, hence
zero if those are constant. The empty coefficient is the
matching sum itself. By Walsh inversion, $f(X)+f(X^c)$ is
constant over this cube, with value the matching sum divided by
$2^{m-1}$. Every $m$-set occurs in such a cube. The converse
follows by pairing opposite vertices.

Apply this to integer multiplicities $x_S$ by setting
$$
                     f(X)=\sum_{S\in\binom Xk} x_S .
$$
Each surviving occurrence is counted at two transversals.
Thus a constant survivor count $h$ is equivalent to
$$
                 f(X)+f(X^c)=g,\qquad h=2^{k-1}g .              \tag{1}
$$
In particular $g$ is an integer. This also recovers the period
divisor sixteen in [rank five](Witt-Period.md#the-exact-density-obstruction)
without classifying the pair residues.

## The exceptional powers of two

All $k$-sets containing one fixed point give $g=m-1$. Those
avoiding it give $g=m+1$. Their difference realizes two with
signed weights, so only the parity of $g$ remains.

Summing (1) over complementary pairs gives
$$
          (m+1)\sum_S x_S=g\binom{2m-1}{m-1}.
$$
If $m+1=2^t$, the binomial coefficient has 2-adic valuation
$t-1$. Indeed twice this coefficient is $\binom{2m}m$, of
valuation equal to the number of ones in the binary expansion
of $m$, by counting factors of two in the factorials. Thus
$g$ is even. This proves the exceptional line of the theorem.

## A signed majority at every other size

Suppose $m+1$ is not a power of two. Write
$m+1=ab$ with $a=2^v$ and $b$ odd, $b\ge3$. Fix a block $J$
of $2a-1$ points, possible even within a $k$-set since
$k=ab-2$. Exactly one side of each balanced partition has a
strict majority of $J$. We realize an **odd multiple** of
this majority indicator as $f$.

For $0\le l\le2a-1$, binomial inversion gives
$$
 \mathbf1_{l\ge a}=\sum_{r=a}^{2a-1}
            b_r\binom lr,\qquad
 b_r=(-1)^{r-a}\binom{r-1}{a-1}.
$$
The coefficients are the alternating partial sums
$\sum_{i=a}^r(-1)^{r-i}\binom ri$. For each $r$, taking
$x_S=\binom{|S\cap J|}r$ gives
$f(X)=(m-r)\binom{|X\cap J|}r$, by counting the facets containing
each fixed $r$-set. Therefore it suffices that the two-part of
$m-r$ divides $b_r$ for every $r$.

Write $r=a+s$, $0\le s<a$. Since $m-r=a(b-1)-(s+1)$
we have $\nu_2(m-r)=\nu_2(s+1)$. For $s=0$ this is zero.
For $s>0$,
$$
 \nu_2\binom{a+s-1}{s}=v-\nu_2(s)\ \ge\ \nu_2(s+1).
$$
Indeed $\nu_2(a+i)=\nu_2(i)$ for $0<i<s$, leaving only
$a/s$ in the valuation. At most one of $s,s+1$ is even
and neither exceeds $2^v$. This proves the divisibility.

Let $D$ be the least common multiple of the odd parts of
$m-r$ in this range. The weights
$$
         x_S=\sum_{r=a}^{2a-1}
              \frac{D b_r}{m-r}\binom{|S\cap J|}r
$$
are integral and give $g=D$. Subtract $(D-1)/2$ times the
signed construction giving two. This realizes one and proves
the remaining line. The [arithmetic replay](matching_periods.py)
checks the formula through rank 256. The proof has no rank cutoff.

## When positivity matters

At $g=1$, nonnegative multiplicities force a simple family.
No two members can be disjoint, since then they fit on opposite
sides of a balanced partition. No two distinct members can
share $k-1$ points, since then they fit on the same side.
Conversely these two restrictions ensure at most one member
between the two sides of every partition. Thus for $k\ge2$
the first candidate $h=2^{k-1}$ meets the average bound
exactly when there is an intersecting family with no repeated
$(k-1)$-face of size $\binom{2m-1}{m-1}/(m+1)$.
The [small Witt design](Witt-Period.md#the-exact-density-obstruction)
realizes this at five. Which other ranks realize the first
permitted constant, and when does the eventual period start?
