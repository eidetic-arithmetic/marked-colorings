# A finite quadratic range for the marked price

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Let $d$ be a positive integer and put
$$
                       t_d=\left\lfloor\frac8\pi(d+1)^2\right\rfloor.
$$
For $KG(2k+2,k)$, $1\le d\le k$, take arbitrary nonnegative
integer point weights of sum $W$. The price at demand $d+e(S)$
is $W+2d+2$ if **either** $k+1\le t_d$ **or** the weights have
support at most $2t_d-1$. For a fold $qk-r$ take $d=k-r$,
$0\le r<k$, and include $q-1$ further units per point in the
weights before testing the support. For small $d$ see also
[the opposite-pair bounds](Twelve-Pairs.md#the-price).

Here is the underlying sign theorem. In **any** two-coloring of
the $m$-sets of $2m$ points, $m\ge8$, the mean over starting sets
of the minimum number of changes on a shortest path to the complement
satisfies
$$
                         G_m<\sqrt{\pi m/2}-1 .                  \tag{1}
$$
In particular for $m\le t_d$ this is strictly less than $2d+1$.
For antipodal signs the number of changes is odd. The
[median reduction and path count](Sphere-Coupling.md#the-square-root-range)
give the price, using $m=\min(k+1,t_d)$. For $k+1<8$ use the
[small ranks](Nine-Routes.md#theorem). At $k=1$ all the sites
are pairwise disjoint.

The square-root order in (1) is necessary even among
antipodal signs. For odd $m$ fix $m$ of the points. Sign by
parity of the number $Y$ of these in the current set. A shortest
path from a uniform set to its complement needs at least
$|2Y-m|$ changes and achieves this by exchanging within the two
parts as long as possible. The mean is $m$ times the central sphere probability in (2) with
parameters $n=2m$, $r=a=m$. By Stirling's formula it is asymptotic
to $\sqrt{m/\pi}$. The optimal leading constant remains open.

## Four steps at either end

Put $n=m+1$ and $s=n-r$. Use
[sphere coupling](Sphere-Coupling.md#the-sphere-inequality)
with four initial and four final steps. We have
$$
 G_m\le 2G_4+\max_{0\le a\le n/2}
       \sum_{r=5}^{n-5}\Delta_r(a),\qquad
 \Delta_r(a)=\frac{2\binom{r-1}b\binom{s-1}{a-b-1}}{\binom na},
 \quad b=\lfloor ra/n\rfloor .                                    \tag{2}
$$
The expression follows from the [telescoping evaluation](Sphere-Coupling.md#the-square-root-range)
by cancellation. It is zero at $a=0$ and symmetric in $r,s$,
also when $ra/n$ is integral.

For $m\ge23$,
$$
                         2G_4\le 177/80+1/m .                    \tag{3}
$$
In fact by the [second four-step inequality](Four-Exchanges.md#two-four-step-inequalities),
with $z_i$ the mean sign product at distance $i$, subtract
$z_1+z_2/4+z_3/4+5z_4/16$ from $177/80$ to bound $2G_4$.
Write $B_i=\binom mi$. By the
[sum of squares identity](Three-Exchanges.md#squared-sums-at-three-levels)
we have $K_i=\sum_{j=0}^i\binom ij B_j z_j\ge0$. The quantity
subtracted has coefficients on $K_i-1$, $i=1,2,3,4$, of
$$
 \frac1m-\frac1{2B_2}+\frac3{4B_3}-\frac5{4B_4},\quad
 \frac1{4B_2}-\frac3{4B_3}+\frac{15}{8B_4},\quad
 \frac1{4B_3}-\frac5{4B_4},\quad \frac5{16B_4}.
$$
They are nonnegative for $m\ge23$, and sum to at most $1/m$
by the ratios of consecutive binomial coefficients. This proves (3).

The [integer check](#replay) verifies (1) from (2) for $8\le m<400$.
We prove the rest uniformly. The point is to retain the loss from
rounding $ra/n$ all the way through the estimate of the sum.

## A local estimate with the rounding error

Let $p=a/n$, $q=1-p$, $x=p-1/2$ and
$\delta_j=\operatorname{dist}(jp,\mathbb Z+1/2)$. For $a>0$,
$r,s\ge5$, we claim
$$
 \begin{aligned}
 \Delta_r(a)&\le L_r\exp\left\{-\frac{x^2}2-
          \frac74\left(\frac{\delta_r^2}r+\frac{\delta_s^2}s\right)\right\},\\
 L_r&=\sqrt{\frac{n+1/2}{2\pi(r-1/2)(s-1/2)}} .
 \end{aligned}                                                     \tag{4}
$$

Write $P_j(u)=\binom ju p^u q^{j-u}$. The exact ratio in (2) is
$2pq P_{r-1}(b)P_{s-1}(a-b-1)/P_n(a)$. We use the usual
Stirling bounds $1/(12j+1)\le\log(j!/\big(\sqrt{2\pi j}(j/e)^j\big))
\le1/(12j)$. We also need for $v>0$ the inequality
$$
          \Gamma(v+1/2)\ge\sqrt{2\pi}(v/e)^v e^{-1/(24v)}.
$$
Indeed let $E(v)$ be the log ratio to $\sqrt{2\pi}(v/e)^v$.
Then $E(v)-E(v+1)$ is the mean of $\log$ on $[v,v+1]$ minus
$\log(v+1/2)$. Expanding about the midpoint gives
$-\sum_{i\ge1}(2v+1)^{-2i}/(2i(2i+1))\ge-1/(24v(v+1))$.
Sum and use $E(v+j)\to0$.

For $(j,u)=(r,b)$ or $(s,a-b-1)$ put $t=(u+1/2)/j$.
Thus $|t-p|=\delta_j/j$. Applying the bounds to
$\Gamma(j)/(\Gamma(jt+1/2)\Gamma(j(1-t)+1/2))$ gives
$$
 \log\big(\sqrt{2\pi j pq}\,P_{j-1}(u)\big)
 \le \frac1{12j}+\frac1{24jt(1-t)}-2j(t-p)^2 .                 \tag{5}
$$
Here $t\log(t/p)+(1-t)\log((1-t)/q)\ge2(t-p)^2$ by its second
derivative. The first two terms in (5) sum to
$$
       \frac1{4j}+\frac{(t-1/2)^2}{6jt(1-t)}
          \le \frac1{4j}+\frac{10}{27}
                         \left(\frac32x^2+3(t-p)^2\right),
$$
since $jt(1-t)\ge(1-1/(2j))/2$. Thus (5) is bounded by
$1/(4j)+5x^2/9-7\delta_j^2/(4j)$ for $j\ge5$.

For the denominator,
$$
 -\log(\sqrt{2\pi npq}\,P_n(a))
 \le\frac1{12npq}-\frac1{12n+1}
 \le\frac1{4n}+\frac1{144n^2}+\frac{10}{27}x^2 ,
$$
using $npq\ge9/10$. The remaining prefactor after cancellation
is $\sqrt{n/(2\pi rs)}\cdot 2\sqrt{pq}$, with
$\log(2\sqrt{pq})\le-2x^2$. This leaves at most $-x^2/2$
in the exponent from the three $x^2$ terms. Finally
$$
 \frac1{4r}+\frac1{4s}+\frac1{4n}+\frac1{144n^2}
       \le\frac12\log\frac{(n+1/2)rs}{n(r-1/2)(s-1/2)}.
$$
Use $-\log(1-u)\ge u+u^2/2$ on the two denominator corrections
and $\log(1+u)\ge u-u^2/2$ on the numerator. This proves (4).

## Summing with a uniform saving

Assume $m\ge400$. Put $L=\sum_{r=5}^{n-5}L_r$. By convexity of
$1/\sqrt{u(m-u)}$ its midpoint values are bounded by the
integrals over the unit intervals centered there. Hence
$$
 L\le\sqrt{\frac{m+3/2}{2\pi}}
       \left(\pi-4\arcsin\sqrt{4/m}\right)
    <\sqrt{\pi m/2}+0.0471-3.1915-1/m .                          \tag{6}
$$
Use $\arcsin y\ge y$, $\sqrt{1+3/(2m)}\ge1+1/(2m)$,
$8/\sqrt{2\pi}>3.1915$ and $(3/4)\sqrt{\pi/2}/\sqrt m<0.0471$.

In fact for **every** $a$ in (2) we can subtract $0.069$ from
$L$. For $p\le0.4$ use $e^{-x^2/2}\le e^{-1/200}$ in (4)
or the zero numerator. This suffices since
$L\ge(m-8)\sqrt{2/(\pi m)}>15$.

For $0.4\le p\le0.5$ use $e^{-7u/4}\le1-1.6u$ on
$0\le u\le1/10$ by convexity and the endpoint values.
This applies with $u=\delta_r^2/r+\delta_s^2/s$. The two terms
give equal sums under $r\leftrightarrow s$. Using
$L_r\ge 1/\sqrt{2\pi r}$, the saving is at least
$$
        \frac{3.2}{\sqrt{2\pi}}\sum_{r=5}^{160}\frac{\delta_r^2}{r^{3/2}}
         \ \ge\ 1.276\sum_{r=5}^{160}\frac{\delta_r^2}{r^{3/2}}
         \ \ge\ 0.069 .                                         \tag{7}
$$
The last elementary interval check is below. Combining (2), (3),
(6), (7) gives (1) since $177/80+0.0471-3.1915-0.069<-1$.

## Replay

Run [sphere_range.py](sphere_range.py) from this directory.

~~~sh
leancap-run python3 -B sphere_range.py
# finite: 40376 tests, minimum slack 2084960 at 32
# mesh: minimum numerator 9084013319813780
~~~

For the finite range use $K=10^8$ and round both terms in (2)
up to multiples of $1/K$. For $8\le m<23$ use the second
four-step inequality with the maximum of the corresponding
linear combination of [distance multipliers](Twenty-Points.md#distance-averages-on-a-slice)
over **all** levels including zero and the even levels. For
$m\ge23$ use (3). Round the square root down using
$\pi>3.14159265$ and integer square root.

For (7) take closed intervals $[i/B,(i+1)/B]$ with $B=20000$.
In units of $1/(2B)$ the distance $\delta_r$ at their midpoint
is $|((2i+1)r\bmod 2B)-B|$. Subtract $r$ and take the positive
part to obtain a lower bound in the same units on the full interval.
Square and sum with weights $\lfloor K/\sqrt{r^3}\rfloor$.
The reported numerator is the minimum of these sums. Divide by
$K(2B)^2$ and multiply by $1.276$ to obtain the last bound.
