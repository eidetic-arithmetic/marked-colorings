# Opposite pairs in a four-cube give rank eleven

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The price

At every fold $11q-r>0$, $0\le r<11$, with arbitrary
nonnegative integer weights of sum $W$, the marked price on
$KG(24,11)$ is
$$
                            24q-2r+W .
$$
At demand $d+e(S)$, $1\le d\le k$, on $KG(2k+2,k)$, the price
is $W+2d+2$ if $k\le11$ or **at most 23 points** are marked.
For $d\ge2$ this improves to $k\le19$ or **at most 39 points**
marked. At rank nineteen the extra case beyond
[nine routes](Nine-Routes.md#theorem) is base demand two.

We combine two operations. The [two-pair comparison](Eleven-Layer.md#comparing-two-opposite-pairs)
charges the smaller of two opposite distances along paths. The
[free diagonal rule](Four-Exchanges.md#two-four-step-inequalities)
changes the available paths on a square by using both elements
of one of its pairs. A four-cube has two different ways to
compare opposite pairs. We use both. A consistency test then
excludes distributions of six-point restrictions incompatible
with a common coloring.

## A metric inequality in all dimensions from twelve on

On the $m$-sets of $2m$ points, $m\ge12$, take any two-coloring
$h$, and let $p_i$ be its probability of disagreement at Johnson
distance $i$. Let $\rho$ be any pseudometric on these sets,
with mean $D_i$ at distance $i$. Suppose
$$
           \rho(X,Y)\le 2s+{\bf1}_{h(X)\ne h(Y)}
              \qquad\text{on Johnson edges}
$$
for $s\ge0$. Put $d_i=D_i-2is$. Then
$$
 -12d_1-85d_2-80d_3+322d_4
          \le 162+29p_1-72p_2+48p_3+101p_4 .                   \tag{1}
$$

Here the signs can be arbitrary. For $i=1,2,3$, let $G_i$
average the minimum number of changes on shortest paths between
uniform distance-$i$ endpoints. We have $d_i\le G_i$ by the
triangle inequality, and $G_1=p_1$.

### Comparing diagonals

Take a uniform core of size $m-4$ and four disjoint pairs outside,
and mark the resulting four-cube as in
[the four-step calculation](Four-Exchanges.md#two-four-step-inequalities).
For each of the eight opposite pairs $a$ write $v_a$ for the cost
computed there, allowing only two blocks of two if all squares
alternate. The actual distance $\rho_a$ is at most $8s+v_a$.

There are 16 unordered pairs $a,b$ whose four cross distances
in the Johnson graph are $1,1,3,3$ and 12 with all four equal
to two. Indeed the other seven diagonals relative to a fixed one
fall into groups of four and three by the number of flipped bits
up to complementation. Write $M_1,M_2$ for the respective means
of $\min(v_a,v_b)$ **within this cube**. If $R_{ab}$ sums the
four cross distances in $\rho$, then $R_{ab}\ge2\max(\rho_a,\rho_b)$
by routing through the two vertices of the other pair. Hence
$$
       \rho_a+\rho_b\le R_{ab}/2+8s+\min(v_a,v_b).
$$
Average separately in the two groups and over cubes. Each distance
class samples the full class uniformly, so
$$
    2d_4-d_1-d_3\le\mathbb E M_1,\qquad
    2d_4-2d_2\le\mathbb E M_2.                                  \tag{2}
$$

### A face score with two extension tests

Use the marked three-cube score $w$ in the array `weight` of
[the checker](twelve_pairs.cpp), in the
[27-class order](Four-Exchanges.md#integer-replay). Let $C$ be
the number of differently colored opposite pairs in the four-cube.
The first finite inequality, for every choice of marks, is
$$
              94M_1+67M_2\le101 C/8+\tfrac18\sum_F w(F)          \tag{3}
$$
over the eight three-faces $F$.

For the second inequality color the triples on six points.
Take $c_i$ the proportion of differently colored pairs at distance
$i$ and $u_i$ their distance class's mean minimum number of changes
on shortest paths, including same-colored pairs. Write $\bar w$
for the expected score on a uniform matching of the six points,
sampling the mark on each alternating square independently from
the two extra triples.

Label the points $0,\ldots,5$. Let $y$ be the four-bit pattern
of the triples on the first four, bit $i$ their color upon omitting
$i$, numbered from the least significant bit. Let $x$ be the
six-bit pattern for the pairs of those four points extended by
point 4, reading the pairs in increasing mask order, and let $z$
be the analogous word at point 5. Put $P(y,x)=0$ except for

| $y$ | Nonzero values as pairs $(x,P(y,x))$ |
|---:|:---|
| 1 | $(11,-2),(52,4),(63,-1)$ |
| 3 | $(30,2),(32,-3),(33,-2),(62,3)$ |

Define $\Phi$ to be the average of
$$
              P(y,x)^2+10P(y,x)P(y,z)
$$
over the $6!$ labelings and the two independent options to reverse
all colors and to read each triple at its complement. For all
colorings of these twenty triples the second finite inequality is
$$
 82c_1+49u_2+14u_3+\bar w+\Phi\le162+29c_1-72c_2+48c_3.         \tag{4}
$$

Use a uniform core of size $m-3$ and six uniform points outside
it, coloring a triple by adjoining the core. Then $\mathbb E\Phi\ge0$.
Indeed to read complementary triples one can take as new core the
points outside the original core and the six points, and work with
$X\mapsto h(X^c)$. The joint law of core and ordered six points
is unchanged. Fix either global coloring, with either choice of
color reversal, then fix the core and the first four further
points. Each of the remaining $m-1\ge11$ points $i$ determines
a value $P_i$ by using it in fifth place. Sampling the last two
positions without replacement, the conditional expectation is
$$
            \frac1{11}\mathbb E\left(\sum_{i\in I}P_i\right)^2
$$
for a uniform eleven-subset $I$ of the remaining points.

The mean of $\bar w$ is exactly the mean score on a random face
in (3) by the [face sampling rule](Four-Exchanges.md#two-local-tests).
Also $\mathbb E u_i=G_i$ since every shortest path fixes the
common points and avoids the points absent from both endpoints.
Thus (3) and (4) bound
$82G_1+49G_2+14G_3+94\mathbb E M_1+67\mathbb E M_2$
by the right side of (1). Apply (2) and $G_i\ge d_i$ to obtain (1).

## Spectral bounds and prices

Suppose $N$ odd names give complementary palettes on the $m$-sets.
Assume the Hamming distance on an edge is at most $2s+1$, equality
only if the sizes sum to $N$, with $s$ a nonnegative integer.
Use (1) for this distance with $h$ the sign of the palette size
minus $N/2$. The edge hypothesis of (1) follows by integrality.

Use the [Johnson levels](Twenty-Points.md#distance-averages-on-a-slice)
for both $h$ and the membership signs of individual names. Each
sign is antipodal, so its disagreement vector is a convex
combination over odd $j$ of the vectors
$$
 b_i(j)=\tfrac12\left(1-
 \frac{\sum_{\ell=0}^j(-1)^\ell\binom j\ell\binom{m-j}{i-\ell}^2}
      {\binom mi^2}\right),\qquad 1\le i\le4.
$$
Set
$$
 A=-12b_1-85b_2-80b_3+322b_4,\qquad
 B=162+29b_1-72b_2+48b_3+101b_4 .
$$
Here are the extrema by substitution over $1\le j\le m$ odd.

| $m$ | $\min A$ | $\max B$ | $(\max B)/(\min A)$ |
|---:|---:|---:|---:|
| 12 | $433/6$ | $5141453/23760$ | $5141453/1714680<3$ |
| 20 | $433/10$ | $27882983/129200$ | $27882983/5594360<5$ |

Sum the lower bound on $A$ over the $N$ names. As $\min A=866/m$,
the subtraction of $2is$ in (1) gives
$$
                       (N-2ms)\min A\le\max B .
$$
This excludes $N=2ms+2d+1$ at $m=12$ for all $d\ge1$, and at
$m=20$ for all $d\ge2$.

A saving gives exactly these palettes after extension to
[complementary increasing families](Cut-Paths.md#an-integer-inequality-on-every-path)
and equalization of the point weights at $s$ by adding stars.
The common $(m-1)$-set gives intersection at least $(m-1)s+d$
on each edge, and the opposite intersection has the same bound.
This gives both edge conditions. For higher dimensions and at most
$2m-1$ marked points, [transfer the palettes](Nine-Routes.md#the-median-components-carry-actual-palettes)
to dimension $m$ before equalizing. The intersection bounds are
preserved. Use [four exchanges](Four-Exchanges.md#the-price)
for $k<11$, and [nine routes](Nine-Routes.md#theorem) when
$d\ge2$ and $k<19$. The matching upper bounds use the ordinary
$d$-fold construction and stars. At rank eleven take $d=11-r$
and add $q-1$ to every weight.

## Integer replay

Use the [checker](twelve_pairs.cpp) with its
[shared cube routines](four_exchanges.cpp).

```sh
g++ -O3 -std=c++17 twelve_pairs.cpp -o /tmp/twelve-pairs
leancap-run /tmp/twelve-pairs
# m = 12, largest upper multiplier 5141453/23760
# m = 20, largest upper multiplier 27882983/129200
# six points: 690 orbits, least slack 390
# four-cubes: 222 sign orbits, 17109811 markings, least slack 0
```

In (3) multiply by 48. This gives coefficients $3\cdot94$
and $4\cdot67$ on the two sums of minima, and six on the score
sum and $101C$. Use every marking on one representative of every
four-cube sign orbit, as in [the shared replay](Four-Exchanges.md#integer-replay).
For (4) use permutations, complementation of triples and color
reversal, all preserving the test. Sum the extension terms over
all $2880$ readings, including repetitions. Sum the face scores
over 15 matchings, each expectation scaled by 64 using all fair
bits. Compute shortest-path changes at distance $i$ by minimizing
over first steps toward the target, using the already computed
values at distance $i-1$. The counts at distances one, two and
three have denominators $90,90,10$, respectively. Thus multiplying
(4) by 2880 clears all denominators. The spectral tests use the
common multiple of the four $2\binom mi^2$ and check each level
against $866/m$ and $(2d+1)866/m$ directly.
