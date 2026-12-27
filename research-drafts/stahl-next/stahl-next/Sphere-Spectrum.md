# Comparing single sphere increments with four-step prices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The finite ranges

At base demand $d+e(S)$, $1\le d\le k$, the marked price on
$KG(2k+2,k)$ is $2d+2+W$ in each row of this table. The weights
are arbitrary nonnegative integers of sum $W$. Either column on
the right suffices.

| Minimum $d$ | Maximum $k$ | Maximum number of weighted points in any rank |
|---:|---:|---:|
| 2 | 23 | 47 |
| 3 | 41 | 83 |
| 4 | 64 | 129 |
| 5 | 92 | 185 |
| 6 | 126 | 253 |
| 7 | 164 | 329 |

For the general quadratic result use [sphere range](Sphere-Range.md#the-bound).
To advance a few steps past its cutoff, we use the sphere coupling
only at **selected radii**, sometimes only one. At dimension 24,
for instance, use the twelfth increment with weight 800 against
one copy of the four-step inequality.

## One inequality at every radius

Use complementary palettes on $m$-sets of $2m$ points, with $N$
odd names and the [edge hypotheses](Twelve-Pairs.md#spectral-bounds-and-prices)
for a common integer weight $s\ge0$. Color sets by the sign of
their palette size minus $N/2$. Let $D_i$ be the mean Hamming
distance, $d_i=D_i-2si$, and $p_i$ the probability of opposite
signs, at distance $i$ in the Johnson graph.

For uniform $(m-1)$-sets $S$ write $a_S$ for the number of positive
extensions. We have, for every $1\le r\le m$,
$$
         d_r-d_{r-1}\le\mathbb E\Delta_r(a_S),
        \qquad p_1=\mathbb E\Delta_1(a_S),                       \tag{1}
$$
where $\Delta$ is the [sphere cost](Sphere-Coupling.md#the-sphere-inequality).
Indeed from a uniform center couple the spheres at $r-1,r$ by the
color-matching rule on each clique of extensions. By the triangle
inequality, the increase in palette distance to the center is at
most the Hamming length of this step, at most $2s$ plus the
indicator of a sign change. Each marginal is uniform on its
sphere. The case $r=1$ samples a uniform edge.

## A reusable test for choosing radii

Write $b_i(j)$ for the [Johnson disagreement multiplier](Twenty-Points.md#distance-averages-on-a-slice)
at level $j$, with $b_0(j)=0$. Use the two forms
$$
 A(v)=-12v_1-85v_2-80v_3+322v_4,\quad
 B(v)=162+29v_1-72v_2+48v_3+101v_4 .
$$
Take any $t\ge0$, $\lambda$ real and nonnegative weights $w_r$.
Set $P=(866t+\sum_r w_r)/m>0$. Suppose at every odd level $j$
we have
$$
             t A(b(j))+\sum_r w_r(b_r(j)-b_{r-1}(j))\ge P .      \tag{2}
$$
This is equality at $j=1$. Then
$$
 (N-2ms)P\ \le\
  \max_{j\ {\rm odd}}\{tB(b(j))-\lambda b_1(j)\}
 +\max_{0\le a\le(m+1)/2}\{\lambda\Delta_1(a)+\sum_r w_r\Delta_r(a)\}.
                                                                    \tag{3}
$$

Indeed sum (2) over all names using their squared level norms.
To replace $D$ by $d$ subtract $2msP$, since $b_i(1)=i/m$.
The [opposite-pair inequality](Twelve-Pairs.md#a-metric-inequality-in-all-dimensions-from-twelve-on)
gives $A(d)\le B(p)$ for $m\ge12$, which we assume here.
For the remaining terms use (1). Move $\lambda p_1$ between the
two expressions by the equality in (1) and maximize separately.
The sign of the palette surplus is antipodal, so only odd levels
enter its term. Color reversal makes $\Delta_r(a)$ symmetric
about $(m+1)/2$. This proves (3).

## Checking the table

Use the coefficients in [sphere_spectrum.py](sphere_spectrum.py),
with $t=1$ except $t=2$ at $m=127$. Run
`python3 -B sphere_spectrum.py` from this directory.
The program uses rational arithmetic on (2) and (3), directly
summing the hypergeometric means. These are upper bounds on
$N-2ms$ from (3), rounded up to millionths.

| Dimensions $m$ | Bounds in order |
|:--|:--|
| 23, 24 | 4.921664, 4.998956 |
| 41, 42 | 6.991075, 6.998165 |
| 64, 65 | 8.992087, 8.999392 |
| 92, 93 | 10.982932, 10.997393 |
| 125, 126, 127 | 12.958473, 12.998937, 12.999126 |
| 163, 164, 165 | 14.987147, 14.996436, 14.998689 |

For a row of the theorem take $m$ to be $k+1$ or the last
checked dimension of that row, whichever is smaller. Smaller
dimensions preceding its checked interval are covered by
[the general bound](Sphere-Range.md#the-bound) at the row's
minimum demand, with cutoffs $22,40,63,91,124,162$ in order.
In the checked interval any saving yields [actual middle palettes](Nine-Routes.md#the-median-components-carry-actual-palettes)
in dimension $m$, transferring by medians when $m<k+1$.
After adding stars to equalize the weights at $s$, these satisfy
the edge hypotheses with $N-2ms=2d+1$, contradicting the bounds.
The standard $d$-fold coloring with added stars gives equality.
