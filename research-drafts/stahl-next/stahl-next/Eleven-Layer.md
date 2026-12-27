# Two opposite pairs and a test on four fixed points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For $KG(22,10)$ with nonnegative integral point weights of sum $W$
the price at **every** fold $10q-r>0$, $0\le r<10$, is
$$
                              22q-2r+W .
$$
Moreover on $KG(2k+2,k)$ in every rank $k\ge2$, demand $d+e(S)$
with $1\le d\le k$ costs $W+2d+2$ if at most **21** points have
positive weight. This extends [the nineteen-point bound](Nine-Routes.md#theorem)
at base one.

It suffices to prove the following middle-layer assertion.
At each eleven-set of 22 points take a palette $P(X)\subseteq[N]$
with $N$ odd. Require complementary palettes at complements
and Hamming distance at most $2s+1$ for every exchange, equality
only for two sizes summing to $N$. Here $s$ is a nonnegative
integer. Then
$$
          \frac{553}{3300}(N-22s)
                    \le \frac{339}{1000}+\frac{1223}{7500}
                    < 3\cdot\frac{553}{3300}.                     \tag{1}
$$
Indeed a saving on 22 points would give these palettes for
$N=22s+2d+1$ by [equalizing the weights](Loaded-Paths.md#theorem),
with $d=10-r$ after adding $q-1$ units at every point.
For the sparse case in larger ranks take $t=11$ in the
[transfer of palettes through median components](Nine-Routes.md#the-median-components-carry-actual-palettes),
then equalize. Smaller ranks are covered by the
[previous bound](Nine-Routes.md#theorem). The upper bounds
use the ordinary Kneser construction and stars.

## Comparing two opposite pairs

Let $h$ color $X$ by whether $2|P(X)|>N$. This is antipodal.
Write $D_i$ for mean palette distance at Johnson distance $i$
and $p_i$ for the probability of unequal colors at that distance.
An edge costs at most $2s$ plus its color change.

Fix eight points present and eight absent, and take all triples
of the remaining six points. In this slice there are ten opposite
pairs of triples. For each pair $a$ let $d_a$ be the palette
distance of its endpoints and $g_a$ the fewest changes of $h$
on a three-step path between them. Then $d_a\le6s+g_a$. Put
$$
                     M=\sum_{a<b}\min(g_a,g_b).
$$
For two different pairs $a,b$ let $R_{ab}$ sum the four cross
distances in the palette metric, two on Johnson edges and two
on Johnson pairs at distance two. Routing through each endpoint
of $b$ gives $2d_a\le R_{ab}$. Similarly $2d_b\le R_{ab}$.
Pay for the larger distance this way and for the smaller by
its sign paths. Thus
$$
             d_a+d_b\le R_{ab}/2+6s+\min(g_a,g_b).
$$
Summing over 45 pairs counts each $d_a$ nine times and each
distance-one and distance-two pair once in the $R_{ab}$.
Average over uniform slices and divide by 90. We obtain
$$
              D_3\le (D_1+D_2)/2+3s+\mathbb E[M]/90 .           \tag{2}
$$
In particular $D_1\le2s+p_1$ gives
$$
 D_3-\tfrac12D_2-\tfrac{47}{300}D_1
   \le \tfrac{553}{150}s+\tfrac{103}{300}p_1+\mathbb E[M]/90 .     \tag{3}
$$

## Using all extensions of four points

Here is a constraint on the distribution of the small colorings
in (2). Label the six points in order. Encode the four triple
colors on the first four points by a four-bit integer $y$.
Encode the colors on the six pairs of those points extended by
the fifth point by a six-bit integer $a$, and similarly by $b$
using the sixth point. In each case read triples or pairs in
lexicographic order, least significant bit first. Before encoding,
reverse all colors if necessary to give the **last** of the four
anchor triples color zero.

Take the following integer-valued functions $v_y$, setting
unlisted values to zero.

| $y$ | nonzero values |
|---:|---|
| 0 | $v_0(0)=-485,\ v_0(63)=212$ |
| 1 | $v_1(11)=-711,\ v_1(52)=482$ |
| 3 | $v_3(1)=-862,\ v_3(30)=96,\ v_3(31)=862,\ v_3(33)=-96$ |

For a coloring of the triples let $\Phi$ be $10^{-10}$ times
the **sum** of
$$
                  v_y(a)^2+9v_y(a)v_y(b)
$$
over all $6!$ orders, both for this coloring and for the coloring
obtained by reading the color of each triple at its complement.

**The mean of $\Phi$ is nonnegative.** First average just the
original readings over all slices and orders. After fixing the
eight present points and the first four further points, there
are ten points left. For each choice of the fifth point $i$ let
$w_i$ be its $v_y$ value. The four anchor colors already fix the
normalization. The remaining two positions sample an ordered pair
$i,j$ of distinct points. Therefore
$$
       \mathbb E(w_i^2+9w_iw_j)=\frac1{10}\left(\sum_i w_i\right)^2 .
$$
For complementary readings swap the eight present and eight
absent points. By antipodality this only reverses all colors,
which disappears under normalization. This proves the assertion.

## The finite inequality

Write $c_i$ for the fraction of cut pairs among the pairs of
triples at distance $i$. For every binary coloring of the triples,
$$
       M/90+c_1/3+(69c_2-224c_3)/500+\Phi\le339/1000.             \tag{4}
$$
The [exact check](eleven_layer.py) enumerates all twenty-bit
words, skipping those reached from a previous word by permuting
the six points, complementing triples or reversing colors. These
operations preserve (4), including $\Phi$ by its symmetrization.
For each representative the check minimizes over all possible
successive internal vertices for each of the ten opposite pairs.
It uses all 1,440 readings in the square test even when some agree.
Everything is integer or rational. From this folder run

```sh
leancap-run python3 -B eleven_layer.py
# orbits 690 local maximum 381084713/1125000000
# spectral minimum 553/3300 spectral maximum 1223/7500
```

The square corrects the local obstruction to averaging. For example,
a coloring by parity of intersection with two of the six points
has $M=12$, $c_1=c_2=8/15$ and $c_3=0$. The left side without
$\Phi$ exceeds $339/1000$.

## The last two spectral bounds

Every distance class of the small slice samples the corresponding
global class uniformly. From (4) and the sign of $\mathbb E\Phi$,
$$
 \tfrac{103}{300}p_1+\mathbb E[M]/90
   \le \tfrac{339}{1000} + (5p_1-69p_2+224p_3)/500 .              \tag{5}
$$
Use the [spectral formula for an odd sign](Loaded-Paths.md#spectrum-of-one-name)
at $m=11$. On the six odd levels $j=1,3,\ldots,11$ the same
check evaluates
$$
 \min_j (b_3-b_2/2-47b_1/300)=553/3300,\qquad
 \max_j (5b_1-69b_2+224b_3)/500=1223/7500 .
$$
Here $b_i=b_i(j)$ are the disagreement numbers in that formula.
Use the maximum for $h$ in (5) and the minimum separately for
every name on the left of (3). Summing gives (1).
