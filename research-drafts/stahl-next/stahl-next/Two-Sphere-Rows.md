# Comparing both cliques of a sphere step

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Color the $m$-subsets of $2m$ points with two colors, arbitrarily.
The mean over starting sets of the minimum number of changes on a
shortest Johnson path to the complement satisfies
$$
                       G_m\le (\sqrt\pi/2+o(1))\sqrt m.        \tag{1}
$$
The estimate is uniform over colorings. The
[parity example](Sphere-Range.md#the-bound) gives the lower
constant $1/\sqrt\pi$.

Consequently, for $KG(2k+2,k)$ at demand $d+e(S)$, $1\le d\le k$,
with arbitrary nonnegative integer point weights of sum $W$,
the price is $W+2d+2$ in either range
$$
              k+1\le (16/\pi-o(1))d^2,\qquad
              |\{i:e_i>0\}|\le (32/\pi-o(1))d^2
$$
as $d$ tends to infinity. Indeed for $m$ in the first range,
with sufficient margin in the $o(1)$, the right side of (1) is
less than $2d+1$. Bounded $m$ also poses no problem since
$G_m\le m$. A saving would require at least $2d+1$ changes
on every such path by the
[path count](Three-Spare-Paths.md#paths-with-three-changes).
For the support range use the
[median reduction](Johnson-Medians.md#reduction-to-the-marked-ground-and-one-extra-coordinate)
first, with $m$ the smaller of $k+1$ and the first range's cutoff
and support at most $2m-1$ if reducing. Repetitions of unmarked
points are [free in the count](Johnson-Trees.md#which-repetitions-cost-anything).
The matching upper bound uses the ordinary Kneser construction and
stars.

The improvement uses the **two** cliques containing each Johnson
edge, one obtained by fixing the intersection and the other by
fixing the union. On each clique we bound the increase of a
potential by a signed imbalance times the same increase, truncated.
The two imbalances at an edge are independent conditional on this
edge and the direction in which it crosses the colors. They can
therefore cancel.

## The finite comparison

Color by $h$ with values zero and one. Fix $m\ge2$ and write
$n=m+1$. For each center $X$ let $f_X$ be any real function on
the middle layer such that for $Y,Z$ adjacent and $Z$ one step
farther from $X$,
$$
                   f_X(Z)-f_X(Y)\le |h(Z)-h(Y)|.
$$
Write $F_i$ for the mean of $f_X(Y)$ over uniform pairs at Johnson
distance $i$. We may take $F_i=G_i$, the mean minimum number of
changes on a shortest path at distance $i$, by appending the last
step to an optimal path. We may also take
$F_i=D_i-2si$ for the
[palette distances](Sphere-Spectrum.md#one-inequality-at-every-radius)
by the triangle inequality.

For $1\le r\le m$ put $s'=n-r$. For $1\le a<n$ define
$$
 P_a=\frac{2a(n-a)}{n(n-1)},\qquad
 C_{a,r}=\frac{(r-x)y-x(s'-y)}{(r-x)y+x(s'-y)},\qquad y=a-x,
$$
where $x$ is a random variable of law
$$
            \Pr(x=j)=\frac{\binom{a-1}j\binom{n-a-1}{r-1-j}}
                               {\binom{n-2}{r-1}}.
$$
The denominator of $C_{a,r}$ is positive since $x\le r-1$,
$y\ge1$. Write
$$
        K_{ab}=\frac2{1/P_a+1/P_b},\qquad
        L_r(a,b)=\mathbb E\left|\frac{C_{a,r}+C_{b,r}}{2}\right|,
$$
using independent variables even when $a=b$. Put
$\bar L_r(a,b)=(L_r(a,b)+L_r(n-a,n-b))/2$.
For any nonnegative weights $w_r$,
$$
       \sum_{r=1}^m w_r(F_r-F_{r-1})
             \le \max_{1\le a,b<n} K_{ab}\sum_{r=1}^m w_r \bar L_r(a,b).
                                                                    \tag{2}
$$

### On a complete bipartite graph

Take a uniform center $X$, then a uniform ordered adjacent pair
$Y,Z$ at distances $r-1,r$ from $X$. Each marginal is uniform
on the corresponding sphere. Fix also the intersection $S=Y\cap Z$.
Among the $n$ extensions of $S$, $r$ belong to the nearer side
and $s'$ to the farther. The choices on those sides are independent
and uniform, and all combinations are edges. The same holds when
fixing $Y\cup Z$ instead and using all deletions.

In either such comparison write $p,q$ for the probabilities of
a change $0\to1$ and $1\to0$ respectively. Put $c=(p-q)/(p+q)$
if $p+q>0$ and $c=0$ otherwise. Set
$$
        u(Y,Z)=\max\{-1,f_X(Z)-f_X(Y)\},\qquad
        v(Y,Z)=h(Z)-h(Y).
$$
We claim
$$
           \mathbb E(f_X(Z)-f_X(Y))\le\mathbb E[c\,v(Y,Z)u(Y,Z)]
                                                                    \tag{3}
$$
on the complete bipartite graph. Same-color steps contribute at
most zero on the left. For any two steps changing colors in opposite
directions the sum of the two increases is nonpositive, by using
the other two steps between the same ends. This remains true after
truncation since each increase is at most one. Thus the mean
truncated increases $u_+,u_-$ of the two kinds satisfy
$u_++u_-\le0$ when both occur. Now
$$
             p u_+ + q u_- \le c(p u_+-q u_-)
$$
by multiplying that last inequality by $2pq/(p+q)$. With at most
one kind the displayed bound is immediate. This proves (3).

### The two conditional distributions

Average (3) over each of the two choices of clique and then take
half their sum. Since $|u|\le1$, we get
$$
          F_r-F_{r-1}\le \mathbb E\left[
                |v|\left|\frac{c_{\cap}+c_{\cup}}2\right|\right].
                                                                    \tag{4}
$$
The unconditional edge $Y,Z$ is uniform. If its colors differ,
orient the **names of the colors** so that $Y$ has color zero
and $Z$ color one. This preserves the absolute value in (4).
Let $a,b$ count the ones in the intersection and union cliques
in that convention.

Given this edge, $X$ contains the point of $Y\setminus Z$,
omits the point of $Z\setminus Y$, and has independent uniform
choices on $Y\cap Z$ and outside $Y\cup Z$. Its $r-1$ points
outside the union specify the additional nearer extensions in
the intersection clique. Its $r-1$ omissions inside the intersection
specify the additional nearer deletions in the union clique.
Thus in the first clique the number of nearer ones has exactly
the law of $x$ above. With $y$ farther ones we have
$p=(r-x)y/(rs')$ and $q=x(s'-y)/(rs')$. The two coefficients
in (4) therefore have the independent laws in $L_r(a,b)$.
Reversing the ordered edge replaces $a,b$ by $n-a,n-b$, so
we can use $\bar L_r(a,b)$ on averaging.

Finally the probability of differing colors on a uniform ordered
edge of the intersection clique is $P_a$. Sampling a uniform
clique then a uniform ordered edge gives the uniform edge, so
$\mathbb E[|v|/P_a]\le1$, reading the summand as zero at $v=0$.
The same holds for $P_b$. Hence $\mathbb E[|v|/K_{ab}]\le1$.
The same edge distribution works for every $r$. Multiply (4)
by $w_r$ and sum to obtain (2).

## The asymptotic constant

Take a sequence $n\to\infty$ with $r/n\to t\in(0,1)$.
Suppose first $a/n\to p\in(0,1)$ and put $A=p(1-p)$.
The hypergeometric mean of $x$ differs from $ra/n$ by $O(1)$,
and the variance is asymptotic to $nt(1-t)A$. By the ordinary
hypergeometric central limit theorem,
$$
       \sqrt n C_{a,r}\ \Longrightarrow
          \mathcal N\left(0,\frac1{4t(1-t)A}\right).
$$
Indeed the numerator of $C_{a,r}$ is $ra-nx$ and the denominator
divided by $n^2$ tends in probability to $2t(1-t)A$. The scaled
variables have bounded second moments. Where $x/n$ is close to
$tp$ this follows by the variance estimate and the lower bound
on the denominator. The exceptional event has probability $O(1/n)$
by Chebyshev, and $|C_{a,r}|\le1$.

If also $b/n\to q\in(0,1)$, put $B=q(1-q)$. Independence and
uniform integrability give
$$
     \lim \sqrt n\,K_{ab} L_r(a,b)
       =\frac{\sqrt{2/\pi}}{\sqrt{(1/A+1/B)t(1-t)}}
       \le \frac1{2\sqrt{\pi t(1-t)}}.                           \tag{5}
$$
For the boundary cases use the
[single-clique estimate](Sphere-Coupling.md#the-square-root-range)
$$
    \frac{P_a}2\left(\mathbb E|C_{a,r}|+\mathbb E|C_{n-a,r}|\right)=\Delta_r(a)
       \le\frac{n\sqrt{(a/n)(1-a/n)}}{\sqrt{(n-1)r(n-r)}} .
$$
For the equality take a uniform split of the clique. The two
directions of change have equal probabilities after averaging
over splits. Conditioning on the two directions gives the two
expectations, since $(p+q)|c|=|p-q|$ in the notation of the
finite comparison. If $p$ is zero or one then
$\sqrt n\,K_{ab}\mathbb E|C_{a,r}|\to0$ since $K_{ab}\le2P_a$.
The other term tends to zero too, by the same estimate at a
boundary limit or by $K_{ab}/P_b\to0$ at an interior limit.

By subsequences (5) bounds the limit superior even for the maximum
over $a,b$. The single-clique estimate bounds $K_{ab} L_r(a,b)$
uniformly by $O(1/\sqrt{\min(r,n-r)})$. Sum (2) with all weights
one, using the maximum separately at each radius. The end intervals
of relative length $\epsilon$ cost $O(\sqrt{\epsilon n})$, and
on any closed interior interval the upper estimate (5) holds with
uniform $o(1)$ by compactness. The integral of its right side from
zero to one is $\sqrt\pi/2$, proving (1).
