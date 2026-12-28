# A common minimum for point cuts and the cost of an antipodal signing

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Cut metrics on high sets](High-Cut-Metric.md) · [The palette distance on one exchange](Three-Spare-Paths.md#paths-with-three-changes) · [Balanced graph alternative](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question)

Take the middle layer $\mathcal V=\binom{[2m]}m$, $m=k+1\ge3$, with a signing $h$ taking opposite bits at complements. High means one. Use $E$ for the edges of its Johnson graph, with one edge from each orbit under complementation. For any antipodal signing $f$ let $\delta_f(X,Y)=[f(X)\ne f(Y)]$. Write $\delta_i$ for this cost for the point function $[i\in X]$.

## Three is the strict threshold

Define
$$
  \tau(h)=\min_{w\ge0}\left\{\sum_E w_e\delta_h(e):
  \ \sum_E w_e\delta_i(e)=1\ \ (\text{all }i),\
     \sum_E w_e\delta_f(e)\ge1\ \ (\text{all antipodal }f)\right\}.       \tag{1}
$$
In words, make every point function a minimum-cost antipodal signing, then minimize the price of $h$. A geodesic to a complement with unit edge weights is feasible, counting orbits with multiplicity. Summing the point equations gives $\sum_E w_e=m$. Thus the minimum is attained and lies between one and the minimum number of changes on any such geodesic.

**Theorem.** If $\tau(h)<3$ then the cut permits no marked saving in any residue. More precisely $\tau(h)$ is the largest real $t$ for which some $s\ge0$ and nonnegative masses $z_f$ on antipodal functions satisfy
$$
    \sum_f z_f=2ms+t,\qquad
    \sum_f z_f\delta_f(e)\le2s+\delta_h(e)\quad(e\in E).                \tag{2}
$$
This equality is for the Hamming inequalities alone. Such masses need not extend to actual palettes on the sites.

Indeed the finite dual maximizes $\sum_f z_f-\sum_i u_i$ with $z_f\ge0$, unrestricted $u_i$, and
$$
        \sum_f z_f\delta_f(e)\le\delta_h(e)+\sum_i u_i\delta_i(e).
$$
Increase the $u_i$ to a common $s\ge0$, adding the corresponding amounts of the point functions. This preserves the objective and gives (2), since an edge exchanges two points. Conversely (2) supplies such a dual point. Attainment holds with rational data.

For the application let demand be $u(S)-r$ and equalize the positive point weights to $s+1$ with additional point stars. This preserves the cut. Put $b=k-r\ge1$. A saving gives $2ms+2b+1$ names extended to monotone complementary palettes $P$, with each $k$-set requiring $ks+b$ names and each high middle set having at most $ms+b$. An edge shares at least $ks+b$ names at its ends and misses at least that many at both ends by complementation. Thus its Hamming length is at most $2s+1$. Two high ends give at most $2s$ by the size bounds, and the same holds for two low ends by taking complements. These are precisely the inequalities in (2) with $t=2b+1$. This argument works with rational masses under the same cut inequalities.

At $\tau(h)=2b+1$, every name in such a saving is a minimizer for **every** optimum in (1). Every edge with positive weight in any optimum attains its Hamming bound. This follows by equality in the two sums, or directly by complementary slackness. In particular the union of the optimal supports gives simultaneous restrictions on the same names.

## Comparisons can be made on any pairs

Write $g_h(X,Y)$ for the minimum number of changes of $h$ on a shortest Johnson path from $X$ to $Y$. In (1) one can instead use any middle pairs, even complementary ones, with cost $g_h(X,Y)$ in the objective and the original $\delta_f(X,Y)$ in the constraints. The minimum is identical. Indeed move each weight onto the edges of a minimizing path, counting multiplicities. Point costs are unchanged because each differing point moves once. Costs of arbitrary signings can only increase. The objective is unchanged, and the new list of comparisons contains all the old ones as special cases.

One may therefore construct a proof by the following procedure.

* Choose a finite weighted graph, allowing loops and parallel edges, with each edge marked for agreement or disagreement. A bit assignment pays the edge weight when it violates that request. Let the minimum total payment be $R>0$.
* At each vertex $v$ choose $X_v\in\mathcal V$ so that for every point $i$ the bits $[i\in X_v]$ form a minimizing assignment.
* On an agreement edge $vw$ take a geodesic from $X_v$ to $X_w$. On a disagreement edge take one from $X_v$ to $\bar X_w$. Count all sign changes with the corresponding edge weights.

A total below $3R$ rules out a saving. Indeed every antipodal signing pays at least $R$ at the endpoints, so placing the weights along these paths and dividing by $R$ gives feasible weights in (1). Conversely (1) itself is obtainable by this rule. Use one representative from each complementary pair as the vertices, requesting disagreement when an edge uses opposite choices of representatives. Every assignment extends to an antipodal signing. The minimum payment is one.

## When the minimum is one

The following conditions are equivalent for the whole high side $\mathcal H$ of the middle layer.

1. $\tau(h)=1$.
2. No $\ell_1$ pseudometric on $\mathcal H$ is strictly below one on Johnson neighbors and strictly above $m-1$ on pairs meeting in one point.
3. The same nonexistence holds if we additionally require distance strictly above $m-2$ on pairs meeting in two points.

Indeed take the high representatives in the preceding procedure. The [projective graph calculation](High-Cut-Metric.md#the-projective-johnson-graph) and cut duality give the equivalence of 1 and 2. Condition 2 implies 3. For the converse take the [dual weights](High-Cut-Metric.md#a-sufficient-metric-obstruction) $u,w$ from 3. Use the near pairs as agreement edges with weights $u$ and far pairs as disagreement edges with weights $w$. All equal bits minimize, with payment $R=\sum w>0$, because flipping a subset $A$ changes the payment by $u(\delta A)-w(\delta A)\ge0$. Every point function ties, since the sum of the point payments is
$$
               2\sum u+2\sum_{VW}|V\cap W|w_{VW}=2mR.
$$
A near edge costs no change of $h$. A far edge of intersection one or two goes to the complement of the other high set in one or two steps. Any such shortest path changes sign exactly once. Thus the construction has total $R$.

In particular the distance-two comparisons add no power to this test on the **full** high side. Intermediate sets in that replacement may be unavailable when using just a subfamily in the metric test. Whenever $\tau(h)=1$ the metric construction gives the [optimal shadow bound](Weighted-Cuts.md#a-shadow-test-on-two-extra-points). The price threshold in (1) still allows $1<\tau(h)<3$.

## Complete graphs and balanced measures

Take $2t+1$ middle sets such that each point occurs $t$ or $t+1$ times. In the complete graph requesting disagreement everywhere, an assignment with $j$ ones pays
$$
                \binom j2+\binom{2t+1-j}2 .
$$
The minimum $t^2$ occurs at the two required sizes. Consequently
$$
                    \sum_{v<w}g_h(X_v,\bar X_w)<3t^2              \tag{3}
$$
excludes a saving. At equality each name takes one side $t$ times and the other $t+1$ times. In particular five high sets with every point in two or three, and ten separate one-change paths to the opposite representatives, suffice. The cost is ten against the threshold twelve. More generally when all $2t+1$ sets are high, the excess above one on each comparison is even, and (3) allows total excess strictly less than $t(t-1)$.

For a probability $\mu$ on middle sets with **each point marginal one half**, let $X,Y$ be independent samples. Then
$$
                     \tau(h)\le 2\,\mathbb E g_h(X,\bar Y).       \tag{4}
$$
For any signing the probability that $f(X)$ differs from $f(\bar Y)$ is $p^2+(1-p)^2$ where $p=\Pr(f(X)=1)$. This has minimum $1/2$, attained by all point functions. Apply the pair version, including the diagonal. At expectation $3/2$ a saving would require every name to have marginal one half as well.

In particular a probability supported on high sets need only satisfy
$$
                \sum_{j\ge1}\Pr\big(g_h(X,\bar Y)\ge 2j+1\big)<1/4.
$$
Each such distance is odd. If there is no balanced probability on the high sets, a one-change path already exists. Indeed strictly separate the center $(1/2,\ldots,1/2)$ from their convex hull. By complementation this represents the whole signing as a strict additive threshold. From a high set to its complement, pair the departures and arrivals arbitrarily and make all nonnegative changes of score before the negative ones. This gives exactly one change.

## A positive semidefinite construction

Choose middle sets $X_1,\ldots,X_q$ as representatives, and let $B$ have rows $2\mathbf1_{X_j}-\mathbf1$. Let $M$ be any nonzero real symmetric positive semidefinite matrix with $MB=0$. On ordered pairs of indices use weight $|M_{ij}|$, requesting disagreement on positive entries and agreement on negative entries. For a sign vector $z\in\{-1,1\}^q$ its payment is
$$
                    \frac{\sum_{ij}|M_{ij}|+z^\top Mz}{2}.
$$
The point columns attain the lower bound by the kernel hypothesis. With $X_j^+=\bar X_j$, $X_j^-=X_j$, the exact sufficient inequality is therefore
$$
          \sum_{ij}|M_{ij}|\,g_h(X_i,X_j^{\operatorname{sign} M_{ij}})
                         <\tfrac32\sum_{ij}|M_{ij}| ,
$$
omitting zero entries. At equality every name in a saving must have its sign vector in the kernel of $M$. The rank-one choice $M=\mu\mu^\top$ recovers (4). The general construction can couple several linear dependencies and use the sign of their combined entry to choose the comparison on each pair.

These tests still require a joint choice. A balanced probability by itself gives no control on the pair costs. A general construction giving the strict inequality in (1) would prove the marked theorem for all ranks with two spare points.
