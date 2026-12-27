# A five-step bound with a price on both exchange degrees

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The bound

Take an antipodal binary coloring of the fourteen-sets of 28
points. Write $p_i$ for its disagreement probability at distance
$i$, and $G_i^*$ for its [mean clipped path cost](Thirteen-Signs.md#the-modified-cost).
At a uniform oriented exchange let $\epsilon$ be its change
indicator and $a,b$ the numbers of changes from its initial
vertex within the two fifteen-cliques containing the edge.
Use the [joint law](Exchange-Flags.md#the-two-sampling-laws)
$U(\epsilon,a,b)$, symmetric in $a,b$.

With $\eta=10^{-6}$ and the constants below,
$$
 G_5^*\ \le\ b_0+\sum_{i=1}^5 b_i p_i+
         \sum_{\epsilon,a,b}U(\epsilon,a,b)D_{\epsilon ab}
                  +3\eta.                                      \tag{1}
$$
The constants are the first five lines of
[fourteen_cubes.txt](fourteen_cubes.txt) divided by $10^{14}$.
They are $b_0,\ldots,b_5$, the 27 marked three-face scores,
$c_1,\ldots,c_4$, the eight parity adjustments, and
$d_{\epsilon jk}$ in lexicographic order with $0\le j,k\le2$.
Set
$$
 \pi(t,j)=\frac{\binom tj\binom{13-t}{2-j}}{\binom{13}2},
 \qquad D_{\epsilon ab}=\sum_{j,k}d_{\epsilon jk}
                  \pi(a-\epsilon,j)\pi(b-\epsilon,k).
$$

The extra term is important. It prices the two cliques
**at the same edge**. The same law constrains how distance-five
paths can continue through the middle spheres.

## Six points with a distinguished edge

Use the [marked five-cube calculation](Thirteen-Cubes.md#the-two-finite-inequalities).
Keep the free choices on alternating squares under the same
sampling rule. The two sums of squares $Q_6,Q_5$ use the last
two groups in the coefficient file. The sparse vectors are
given as in the [earlier replay](Thirteen-Cubes.md#integer-replay)
but with divisor $10^7$. In $Q_6$ replace the multiplier 11 by
12, and in $Q_5$ the multiplier 18 by 20. The [squares proof](Thirteen-Cubes.md#two-nonnegative-averages)
uses all 13 choices of the extra point on six-point restrictions
and all 11 choices on parallel facets, respectively.

In a triple coloring on six points let $\bar d$ be the mean
$d_{\epsilon jk}$ on a uniform directed edge, taking the two
cliques in random order. The counts $j,k$ exclude **both**
endpoints. For instance at $012\to013$ count changes from
$012$ to $014,015$ on one side and $023,123$ on the other.
The first finite test is
$$
               \bar w+Q_6\le b_0+\sum_{i=1}^3 b_i u_i
                                  +\bar d+\eta,                 \tag{2}
$$
with $\bar w$ the average marked score and $u_i$ the local
disagreement proportions. Triple complementation exchanges the
cliques, so averaging that example over permutations and
complement suffices. On a uniform six-point restriction, given
the edge in the full graph, each side selects two further
vertices uniformly without replacement, independently on the
two sides. This is the [corner projection](Exchange-Flags.md#passing-to-smaller-grounds)
with sample size three. It gives exactly the $U$ term in (1).

## Five pairs with a common list of diagonal costs

On a five-cube use the [individual diagonal constraints](Thirteen-Cubes.md#individual-diagonal-constraints)
and the same parity corrections. As in [the clipped test](Thirteen-Signs.md#five-steps-at-either-end),
take $v_u$ at most two plus the disagreement for each of the
sixteen opposite pairs. Thus $v_u=g^*$ is admissible. The second
finite test is
$$
 \frac1{16}\sum_u v_u+Q_5
 \le \bar w_5 + b_4\widehat p_4 + b_5\widehat p_5
                     +\sum_{l=1}^4 c_l\widehat q_l+\eta.        \tag{3}
$$
Here $\widehat q_l$ measures disagreements in the change
indicators along an axis at distance $l$ across the remaining
axes, averaged over the axis. On the full layer the change
indicators for a fixed exchange are even under complement on
the remaining 26 points. The test
$$
            \sum_{l=1}^4 c_l B_l(j;13)\le\eta
                      \qquad(j=0,2,\ldots,12)
$$
with the [slice multipliers](Twenty-Points.md#distance-averages-on-a-slice)
therefore bounds the mean of the $c$ term by $\eta$.

Average (2) and (3). Each marked three-face has the same law in
the two tests, and a random diagonal gives a uniform pair at
distance five. Dropping the two nonnegative mean squares and
using the last spectral estimate proves (1).

## Integer replay

[The checker](fourteen_cubes.cpp) reuses the marking, orbit
and diagonal enumeration of [the earlier checker](thirteen_cubes.cpp).
For (2) it multiplies the slack by $2880\cdot10^{14}$. For
(3) it uses $480\cdot10^{14}$, so the product of the two
facet scores in a square has multiplier $120(8-t)$ when
there are $t$ changes along the axis and the sign is used.
Without the sign this multiplier is $120\cdot8$.
The signed 64-bit Gram entries are bounded by $64\cdot10^{14}$
in absolute value. The sums of tests use signed 128-bit integers.
Use assertions.

~~~sh
g++ -O3 -std=c++17 fourteen_cubes.cpp -o /tmp/fourteen-cubes
leancap-run /tmp/fourteen-cubes < fourteen_cubes.txt
# even derivative spectrum OK
# six points: 690 orbits, least slack 281934484632
# four-cubes: 222 sign orbits, 17109811 markings
# five-cubes: 648843 representatives, 2556550 lists, least slack 38104038720
~~~
