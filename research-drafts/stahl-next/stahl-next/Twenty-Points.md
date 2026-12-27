# Rank nine on twenty points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The price

For every $b=9q-r>0$, $0\le r<9$, and arbitrary nonnegative
integer point weights $e_i$ of sum $W$, the least number of names
for demand $b+e(S)$ on the nine-sets of twenty points is
$$
                          20q-2r+W.
$$
As usual the sets carrying any one name must be intersecting.

The new case is base demand one. We use [the twenty-triple
inequality](Three-Exchanges.md#a-local-inequality-on-twenty-triples)
on the **sign of the palette surplus**, while charging the displacement
of every individual name to the same shortest paths. A saving would
force the individual names very close in aggregate to linear functions
and the surplus very far from linear. On the balanced slice these two
conclusions conflict even for arbitrarily many names. The subsequent
[five-exchange proof](Five-Exchanges.md#theorem) gives a shortest
path with only one sign change for *every* antipodal signing of
this slice.

## Two prices for a displacement

Absorb $q-1$ into every weight and write $d=9-r$. A saving persists
if we raise all resulting weights to a common integer $s$, adding
stars. Suppose then that $N=20s+2d+1$ names suffice for demand
$9s+d$. Extend to [complementary increasing palettes](Cut-Paths.md#an-integer-inequality-on-every-path).
On ten-sets $X$ put
$$
 f_c(X)=2{\bf1}_{c\in P(X)}-1,\quad H=\sum_c f_c,\quad
 h=\operatorname{sgn}H,\quad R=H-h .
$$
These functions are antipodal, and $H$ is odd-valued. Use uniform
measure throughout. Write $p_i(f)$ for the probability a sign differs
on a uniform pair at Johnson distance $i$. A Johnson step exchanges
one point for another.

On adjacent $X,Y$, both the intersection of their palettes and the
complement of the union contain at least $9s+d$ names, by demand
on the common nine-sets. The Hamming distance thus satisfies
$$
 \begin{aligned}
 D(P(X),P(Y))&\le 2s+1-\tfrac12|H(X)+H(Y)|\\
 &=2s+{\bf1}_{h(X)\ne h(Y)}-\tfrac12|R(X)+R(Y)|.
 \end{aligned}                                                     \tag{1}
$$
For distance three take a shortest path minimizing the number of
changes of $h$. Use (1), the triangle inequality and
[the bound on the mean minimum](Three-Exchanges.md#a-local-inequality-on-twenty-triples)
to get
$$
 \sum_c p_3(f_c)\le6s+L(h),\qquad
 L(h)=\frac{19p_1(h)+8p_2(h)+7p_3(h)}{18}.                       \tag{2}
$$
At distance one keep the magnitude term. Every edge occurs equally
often in the cliques of eleven ten-sets above a nine-set. In such a
clique the mean of $|R(X)+R(Y)|/2$ on distinct pairs is at least
$5/11$ times the mean of $|R|$. Indeed integrate the signed indicators
of $|R|\ge t$ for $t>0$. Absolute values of pair sums integrate
exactly, also for opposite signs. If $a$ indicators are nonzero, the
ratio for $a>0$ is at least
$1-2\lfloor a^2/4\rfloor/(10a)\ge5/11$, by counting opposite
nonzero pairs. Consequently
$$
 \sum_c p_1(f_c)\le2s+p_1(h)-\tfrac5{11}\mathbb E|R|.           \tag{3}
$$

## Distance averages on a slice

On the $m$-sets of $n\ge 2m$ points define
$$
 Q_j(i)=\frac{\sum_{\ell=0}^j(-1)^\ell\binom j\ell
       \binom{m-j}{i-\ell}\binom{n-m-j}{i-\ell}}
              {\binom mi\binom{n-m}i},\qquad 0\le i,j\le m,
$$
using zero for out-of-range binomials. The kernel $Q_j$ of distance
is positive semidefinite and the operator averaging at distance $i$
has multiplier $Q_j(i)$ on level $j$.

Here are details. Filter functions on the slice by the spans of
containment indicators of sets of size at most $j$. Level $j$ is the
part of this span orthogonal to the preceding one. Averaging at
distance $i$ sends the containment indicator of a fixed $j$-set
to a function of its intersection size with the argument. Expanding
in binomial coefficients of this size gives the original indicator
times a scalar independent of the $j$-set, plus lower terms.
Self-adjointness gives scalar action on each level. To find the
scalar use the product of $j$ membership differences on disjoint
pairs of points. It lies on level $j$ by swapping a pair missed by
each lower monomial. At a set choosing the first point in each
pair, a nonzero product after the exchange requires reversing
$\ell$ whole pairs and otherwise exchanging outside those pairs,
giving the formula. Averaging the outer product of this function
under relabelings, then normalizing to diagonal one, gives precisely
$Q_j$ by the same count. This proves positivity.

On the balanced slice complementation has multiplier $(-1)^j$.
Thus an antipodal sign $f$ has only odd levels. Each $p_i(f)$
is the average of $(1-Q_j(i))/2$ with weights the squared norms
of its level projections. For $(n,m)=(20,10)$ the table is

| Level | $p_1$ | $p_2$ | $p_3$ | $L$ |
|---:|---:|---:|---:|---:|
| 1 | $1/10$ | $1/5$ | $3/10$ | $14/45$ |
| 3 | $27/100$ | $32/75$ | $299/600$ | $7219/10800$ |
| 5 | $2/5$ | $68/135$ | $91/180$ | $8191/9720$ |
| 7 | $49/100$ | $343/675$ | $3577/7200$ | $364021/388800$ |
| 9 | $27/50$ | $37/75$ | $301/600$ | $10631/10800$ |

Let $P$ now denote orthogonal projection onto level one, $B=I-P$,
and set
$$
 \alpha=\|Ph\|_2^2,\qquad w(f)=\|Bf\|_2^2,\qquad T=\sum_c w(f_c).
$$
From (2), since $2d+1\ge3$,
$$
 \tfrac9{10}+\left(\tfrac{3577}{7200}-\tfrac3{10}\right)T
 \le \tfrac{10631}{10800}
       -\left(\tfrac{10631}{10800}-\tfrac{14}{45}\right)\alpha.
$$
In particular, using (3) as well,
$$
 T<0.429-3.41\alpha,\qquad \alpha<0.126,\qquad
 \mathbb E|R|\le(0.54-0.30)\tfrac{11}{5}=0.528.                \tag{4}
$$

## A finite rigidity estimate

For every antipodal sign $f$ on the ten-sets of twenty points,
$$
 w(f)<0.186\quad\Longrightarrow\quad
 \min_{i,\ \sigma=\pm1}\Pr(f\ne\sigma\epsilon_i)\le0.64w(f),
 \qquad \epsilon_i(X)=2{\bf1}_{i\in X}-1 .                      \tag{5}
$$
Use $a_i=\langle f,\epsilon_i\rangle$. The coordinates sum to zero
and their off-diagonal inner products are $-1/19$, so
$Pf=\sum b_i\epsilon_i$ for $b_i=19a_i/20$. Denote the minimum
in (5) by $\delta=(1-\max|a_i|)/2$.

First suppose $\delta\ge0.35$. Then $|b_i|\le0.285$.
Round the coefficients to the nearest point of a grid of spacing
$1/5$, translating **the whole grid** by a uniform offset in one
period. Each mean squared rounding error is $1/300$. On subtracting
their mean, the coefficient errors give the same function error.
By the coordinate inner products the expected squared norm of this
error is at most $20^2/(19\cdot300)$. For some offset the rounded
form $U$ therefore satisfies
$$
 \|f-U\|_2^2=w(f)+\|Pf-U\|_2^2\le w(f)+20^2/(19\cdot300).
$$

After subtracting the same constant from all coefficients the
rounded values lie in $\{0,1,2,3\}/5$, as the original range has
length at most $0.57$. Each differs from the rounded mean by at
most $0.285+0.2=0.485$. For all such forms
$$
              2\mathbb E|U|-\mathbb E U^2
                   \le \frac{3267264}{25\binom{20}{10}} .
$$
Here is the entire finite test. For counts $c_0,\ldots,c_3$ of the
four values summing to 20 put $z=\sum i c_i$. Keep the counts with
$2|20i-z|\le97$ whenever $c_i>0$. For each such row sum
$$
        (10|t|-t^2)\prod_i\binom{c_i}{k_i},\qquad
        t=2\sum i k_i-z,
$$
over nonnegative $k_i$ summing to ten. This counts $5U=t$ on
every ten-set. Of 1,771 rows, 1,689 pass and the largest sum is
3,267,264. Thus $1-w(f)\le 2\mathbb E|U|-\mathbb E U^2+
20^2/(19\cdot300)<0.78$, impossible. The
[integer check](twenty_points.py) also prints both distance tables.
Run `leancap-run python3 -B twenty_points.py` from here.

It remains to treat $0<\delta<0.35$. By permuting and reversing
sign let $\epsilon_1$ be nearest. Conditional on containing point
one, the disagreement set becomes a family $\mathcal D$ of
$\delta\binom{19}9$ nine-sets on the other nineteen points, by
antipodality. Take two independent uniform members of $\mathcal D$
and let $I$ be their Johnson distance. Since $P$ has projection
kernel $(19/20)\sum_i\epsilon_i(X)\epsilon_i(Y)=19(1-I/5)$
on the half containing point one, we get
$$
 4\delta-w(f)=\|P(f-\epsilon_1)\|_2^2
              =76\delta^2(1-\mathbb E I/5).
$$
Indeed $f-\epsilon_1$ is $-2$ on this family, $2$ on its antipodes
and zero elsewhere.

Use the distance kernels above with $(n,m)=(19,9)$. The function
$$
 \tfrac{80}{17}+\tfrac{3150}{17}Q_3+90Q_4+1560Q_5+
             960Q_6+3960Q_7+2340Q_8+2340Q_9
$$
has values $(11440,1,2,3,4,5,6,7,8,-1421)$ in distance order.
Its expectation is at least $80/17$ by positivity and at most
$\mathbb E I+11440/|\mathcal D|$. Hence
$$
                 w(f)\ge \frac{\delta(36-76\delta)}{17}.        \tag{6}
$$
This exceeds $0.186$ throughout $[0.12,0.35]$ by concavity and
the endpoints. Below $0.12$ it implies (5), which is also immediate
at $\delta=0$.

## Comparing the signs

The projection kernel has diagonal 19, so
$|Ph|\le\sqrt{19\alpha}$ pointwise. We have
$$
 \sum_c\langle f_c,Bh\rangle=\langle H,Bh\rangle
    \ge 1-\alpha-0.528(\sqrt{19\alpha}-1)_+,                    \tag{7}
$$
because $R=h|R|$. For $w(f)\ge0.186$, Cauchy gives
$\langle f,Bh\rangle\le\sqrt{w(f)}\le2.32w(f)$.
For smaller $w(f)$ subtract the nearest signed coordinate, which
is orthogonal to $Bh$. By (5),
$$
 \langle f,Bh\rangle\le 2\delta(1+\sqrt{19\alpha})
           \le 1.28(1+\sqrt{19\alpha})w(f).
$$
Thus the left side of (7) is at most
$\max(2.32,1.28(1+\sqrt{19\alpha}))T$.

For $\alpha\le0.03$ this is at most $2.32T$,
strictly below $1-\alpha$ by (4). For the remaining ranges
the following bounds use the left endpoint in (4) for $T$
and the right endpoint everywhere else.

| Range of $\alpha$ | Upper bound for the sum | Lower bound from (7) |
|---|---:|---:|
| $[0.03,1/19]$ | $0.837$ | $0.947$ |
| $[1/19,0.08]$ | $0.716$ | $0.796$ |
| $[0.08,0.126]$ | $0.511$ | $0.584$ |

All ranges contradict (7). This excludes one saving. The upper
bound uses the stars together with the ordinary $d$-fold
construction, proving the price.
