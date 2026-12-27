# Paths when every mixed corner is uniform

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Predictable switches](Predictable-Paths.md) · [Block switches](Block-Paths.md)

## A coupling criterion with no inspection order

Take two jointly distributed transversals $X,Y$ of a fixed
matching of $n$ pairs. Suppose that for **every** deterministic
subset of coordinates, using $Y$ there and $X$ on the rest
gives a uniform transversal. There is no independence
requirement between the endpoints. Let
$$
 I=\{i:X_i\ne Y_i\},\qquad K=|I|,\qquad
                 L=\mathbb E\big[\mathbf1_{K>0}\log(2n/K)\big],
$$
with the summand zero at $K=0$. For any binary coloring on
the middle Johnson layer the expected least number of
changes on a shortest path between the transversals is at
most
$$
              2\Pr(K>0)+C\sqrt{L\,\mathbb E K}.                \tag{1}
$$
Thus one can also bound the expected positive part of the
excess of Hamming distance over $2sK$ for any palette with
edge distance at most $2s+1$, by using its parity.
As in the fixed-pair result, points outside the matching
can be held fixed. If some fixed coordinate always belongs
to $I$, one can replace $L$ by $\log 2$.

In particular the hypotheses are just linear constraints
on the distribution of the two endpoints. The logarithm
arises in allowing an empty pair to be chosen from the
switched set with no assumption that it can be recognized
from an intermediate row.

## Cancellation conditional on a mixed corner

Independently of $X,Y$ sample independent Bernoulli coins
$\xi_i$ of parameter $0<p<1$. Use $Y_i$ where $\xi_i=1$ and
$X_i$ elsewhere to form $S$. Set
$$
                    Z_i=(\xi_i-p)\mathbf1_{i\in I}.
$$
For **every** nonempty subset $B$,
$$
                   \mathbb E\left[\prod_{i\in B} Z_i
                                     \ \middle|\ S\right]=0.    \tag{2}
$$
In fact $S$ is independent of the coins by hypothesis, so
(2) holds first without the membership indicators. For any
coin $i\in B$ the contribution from $X_i=Y_i$ is zero even
when multiplied by a function of $S$ and by membership
indicators at other coordinates, since on this event $S$
does not use that coin. This inserts the indicators one at
a time.

Consequently for any functions $g_i(S)\in[-1,1]$ and
$0<\theta\le1/2$,
$$
   \mathbb E\prod_i(1+\theta g_i(S) Z_i)=1,
   \qquad
   \mathbb E \exp\left(
       \theta\sum_i g_i(S)Z_i-\theta^2\sum_i Z_i^2\right)\le1.  \tag{3}
$$
Use $\log(1+x)\ge x-x^2$ for $|x|\le1/2$ after expanding
the product for the equality.

## Choosing a missing pair

For each possible empty pair $e$, omit that pair in $S$.
For $i\ne e$ let $h_{ei}(S)$ be the color after filling
pair $i$ in that row, and put $h_{ee}=0$. Write
$W_e=\sum_i h_{ei}(S)Z_i$.
We claim
$$
     \mathbb E\left[\mathbf1_{K>0}\frac1K
                    \sum_{e\in I}|W_e|\right]
                    \le C\sqrt{p(1-p)L\,\mathbb E K}.          \tag{4}
$$
To see this, average the exponentials from (3) over the
$2n$ signed choices $g_i=\pm h_{ei}$. Their mean $T$ has
expectation at most one. When $K>0$, retain just the
$K$ terms for $e\in I$ with sign chosen to give $|W_e|$.
The arithmetic-geometric mean inequality gives
$$
       \log T\ge \log(K/(2n))+
                \frac{\theta}{K}\sum_{e\in I}|W_e|
                -\theta^2\sum_i Z_i^2.
$$
When $K=0$ the mean is exactly one. Use
$\mathbb E\log T\le0$ and
$\mathbb E\sum_i Z_i^2=p(1-p)\mathbb E K$.
Thus the left side of (4) is at most $L/\theta+\theta V$
for $V=p(1-p)\mathbb E K$. It is also at most
$\mathbb E\sum_i|Z_i|=2V$. For $V\ge4L>0$ take
$\theta=\sqrt{L/V}$, and otherwise use the direct estimate.
This proves (4), with the case $L=0$ immediate.

Given the endpoints and $K>0$, choose a uniform $e\in I$
to keep empty. Apply the
[fixed-endpoint integral](Predictable-Paths.md#the-integral-that-removes-the-random-subset-size)
on $I\setminus\{e\}$. Its numerator before averaging over
coins is exactly $|W_e|$. The row does not use the coin on
the omitted pair. By (4) the mean integral is at most
$C\sqrt{L\mathbb E K}\int_0^1 dp/\sqrt{p(1-p)}$, yielding
(1) after including the first and last steps.
More generally suppose a fixed coordinate $e$ switches whenever
$K>0$. Using it as the empty pair gives the explicit upper bound
$$
     2\Pr(K>0)+\pi\sqrt{\mathbb E K-\Pr(K>0)} .
$$
Indeed (2) for two distinct indices makes the cross terms of
$\mathbb E W_e^2$ zero. The diagonal terms sum to at most
$p(1-p)\mathbb E|I\setminus\{e\}|$ by independence of the coins
from the endpoints. Apply Cauchy–Schwarz and integrate as above.
This implies the asserted constant in place of $L$ when that
coordinate always switches.
