# Twelve points by the cost of diversity

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

See also the [perfect matching theorem](matching-cube.md#theorem), which gives an independent proof on a smaller graph.

## Theorem

For all nonnegative integer point weights on twelve points, with sum $W$,
the price of demand $1+e(S)$ on five-sets is **$4+W$**. In particular
$\chi_{5q-4}(KG(12,5))=12q-8$ for every positive integer $q$.

An ordinary coloring plus full stars gives the upper bound. For the
uniform consequence put weight $q-1$ on every point. Together with
[the other residues](five.md#theorems) this settles every fold at twelve.

Suppose $b=W+3$ intersecting families suffice, with $W$ least.
[The three-mark theorem](trace-bound.md#exact-price-for-three-marked-points)
gives $W\ge4$. No family lies in a star. At a marked center remove
that family and consume one mark. At an unmarked center restrict away
from it. The remaining $W+2$ families on eleven points have capacity
$210(W+2)$ by Erdős–Ko–Rado, short of $462+210W$ by 42.

## Two ways to finish a deletion

Replace any chosen families by full stars at points of maximum degree.
Write $H$ for the sum of their diversities, the numbers of members
outside the chosen stars. The remaining $j$ families must supply
$1-x(S)$ up to $H$ missing incidences, where $x_i$ is the number of
chosen centers at $i$ minus $e_i$. The entries sum to $3-j$.
Sort them increasingly. If $H<126$, an intact complementary pair
on the first ten points gives $\sum_{i\le10}x_i\ge 2-j$.
Thus $x_{11}\le0$, since two positive tail entries would overspend
the total.

* Leaving **two** families is impossible if $H<42$. The first eleven
  points need at least $462-H>420$ memberships.
* Leaving **three** is impossible if $H<22$. If $x_{12}>0$, the first
  eleven need at least $462+210-H>630$. Otherwise all entries are zero.
  A random cycle on twelve points has 36 stable five-sets, so the
  expected number of missed stable sets is at most $36H/792<1$.
  Some cycle gives a three-coloring of its stable graph, contrary to
  Schrijver's theorem.

## How many exceptions can be afforded?

Put $g=|\mathcal F|-\Delta(\mathcal F)$ and $L=330-|\mathcal F|$.
For each nonstar intersecting family on twelve points,
$$
 L\ge12+2\min(g,8),\qquad g\ge9\ \Longrightarrow\ L\ge42.
$$

For $g\ge28=\binom86$ use [Kupavskii–Zakharov, as stated in
Theorem 1](https://arxiv.org/pdf/1709.02829#page=1) with $n=12,k=5,u=3$.
The size is at most $330+28-\binom84=288$.
For smaller $g$, complement the exceptions on the eleven other points.
Every four-set in the lower shadow of the resulting six-sets is forbidden
at the center. Thus $L$ is at least the Kruskal–Katona four-shadow
bound minus $g$. Its values for $g=1,\ldots,27$ are
$$
\begin{array}{c|rrrrrrrrr}
1\text{–}9 &14&23&28&30&30&29&28&37&42\\
10\text{–}18 &44&44&43&42&47&49&49&48&47\\
19\text{–}27 &49&49&48&47&47&46&45&44&43
\end{array}
$$
To reproduce a row, greedily expand $g=\sum_i\binom{a_i}i$ starting
at $i=6$ and decreasing the index until the remainder vanishes.
Replace each bottom index by $i-2$ (negative gives zero), then subtract $g$.

The decisive budget is independent of the marks:
$$
 \sum L\le330b-792-330W=198.
$$
Call a family large in diversity if $g\ge9$. Four such families
would cost at least $4\cdot42+3\cdot14>198$ since $b\ge7$.

If there are three, leave those three. The other $W$ families have
$12W+2H\le198-126$, hence $H\le12$. Otherwise leave the two largest
diversities. Every removed diversity is at most eight. The average of
the smallest $b-2$ truncated values is at most the overall average, so
$$
 H\le (b-2)(99/b-6)\le 285/7<42.
$$
The middle expression decreases for $b\ge7$. Both cases contradict
the [deletion bounds](#two-ways-to-finish-a-deletion).

This argument uses only $W\ge4$ from the local analysis. For the
same proof one could instead settle just the patterns of total weight
at most three. At thirteen points the budget grows to 693 and the
three-family stopping rule no longer has this force.
