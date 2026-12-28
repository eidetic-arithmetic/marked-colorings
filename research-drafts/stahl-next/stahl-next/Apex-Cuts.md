# One extra vertex gives an exact maximum-cut test for all ranks

**Jason Gray and Nick Etz**

Research, proof and checking assisted by OpenAI models.

[Balanced graphs](Balanced-Row-Graphs.md#the-price-test) · [Boolean cube formulation](Boolean-Flow-Prices.md#the-cube-optimization) · [Middle-layer version](Signing-Costs.md#three-is-the-strict-threshold)

Fix a complementary cut in the band $k\le |A|\le n-k$ on $N=[n]$, $n=2k+h$, $h\ge1$. Its low sets $\mathcal L$ include all $k$-sets. Take $1\le r<k$ and put $b=n-2r-1$. The last residue $r=k-1$ has $b=h+1$.

Use a graph on $\mathcal L$ with an extra vertex $\infty$. Join disjoint rows and join $\infty$ to every row. In a cut fix the bit at $\infty$ to one, and write $J$ for the set of rows with bit one. Let $\delta_J$ be the indicator of **uncut** edges. All $J$ are allowed. The $n$ distinguished cuts take $J_i=\{A:i\in A\}$. Write $\delta_i=\delta_{J_i}$.

| Edge | $j_e=\sum_i\delta_i(e)$ | Cost $c_e$ |
|---|---:|---:|
| $AB$ disjoint | $n-\lvert A\rvert-\lvert B\rvert$ | $j_e-1$ |
| $\infty A$ | $\lvert A\rvert$ | $j_e-r$ |

The table entries are positive for $j_e$ and nonnegative for $c_e$. Two low sets cannot be complementary.

## The dichotomy

Minimize $\sum_e c_e w_e$ over nonnegative edge weights such that
$$
             \langle w,\delta_i\rangle=1\quad(i\in N),
       \qquad\langle w,\delta_J\rangle\ge1\quad(J\subseteq\mathcal L).
                                                                    \tag{1}
$$
Thus every point gives a maximum cut with uncut weight one. Denote the minimum by $\sigma_r$.

**Theorem.** Exactly one of the following occurs.

* $\sigma_r<b$. The weights yield a balanced measure of load-to-defect ratio greater than $r$, excluding savings at all markings in this residue.
* $\sigma_r=b$. There are rational $s\ge0$ and nonnegative rational masses $y_J$ on **arbitrary cuts** such that
$$
        \sum_J y_J=ns+b,\qquad
        \sum_J y_J\delta_J(e)=s j_e+c_e\quad(\text{all }e).         \tag{2}
$$
Every positive-mass $J$ in (2) is intersecting, and the masses are exactly a fractional marked saving with point weights $s+1$. For an actual saving at some fold it is necessary and sufficient that (2) have an integral solution.

There are no isolated rows before adjoining $\infty$, since every row misses a $k$-set. Each triangle $\infty AB$ with $A,B$ disjoint, of unit edge weights, satisfies (1) and has cost exactly $b$. Also $\sum j_e w_e=n$, so the program is bounded and attains a rational minimum.

The dual maximizes $\sum y_J-\sum u_i$ with $y_J\ge0$, $u_i$ unrestricted and
$$
         \sum_J y_J\delta_J(e)\le c_e+\sum_i u_i\delta_i(e).
$$
Raise every $u_i$ to the same $s\ge0$, adding the same increments to the corresponding point cut masses. This keeps feasibility and value. At value $b$, sum the inequalities around any triangle $\infty AB$. Each cut leaves at least one edge uncut and the total allowance is $ns+b$. Hence every inequality in the triangle is an equality. Every cut of positive mass leaves just one of the three edges uncut, so cannot include both $A,B$ in $J$. The triangles cover all edges. This proves (2) and intersection simultaneously.

On the edges to $\infty$, (2) says that row $A$ has exactly $(s+1)|A|-r$ names. Conversely a fractional saving on the cut can be equalized by adding stars, and trimmed to these counts on the low sets independently. One may increase $s$ first to make all counts positive. Each name now has an intersecting set of rows, so each triangle gives equality on the third edge too. The same proof applies with integral weights and actual names. The [extension and completion argument](Balanced-Row-Graphs.md#the-price-test) gives the interpretation at an arbitrary fold. In particular the integral claim concerns existence for some fold, without an upper bound on $s$.

## The margin measures pair errors

There is also an exact meaning for $\epsilon=b-\sigma_r$ away from zero. Take mass $ns+b-\epsilon$ of names and give each row $A$ an arbitrary subset $Y_A$ of them. Write $D_A=(s+1)|A|-r-|Y_A|$. Then $\epsilon$ is the least nonnegative real for which some $s\ge0$ allows
$$
       D_A\ge0,\qquad D_A+D_B+2|Y_A\cap Y_B|\le\epsilon
                                    \quad(A\cap B=\varnothing).
$$
Indeed the first inequalities are the dual bounds at $\infty$. The others are the remaining bounds after using the formula for the names present in both or neither. The same $\epsilon$ accounts for the reduction in total mass and limits the local errors. In particular at an integral loss of one and integral data, the rows with a deficit form an intersecting family, and no disjoint pair shares a name. Adding one name on that family would give an actual saving. This explains why a loss of one with these local conditions already suffices for reconstruction.

## Converting the weights in both directions

Let $w_{AB}$ denote ordinary edge weights, $v_A=w_{\infty A}$, $W=\sum_{AB} w_{AB}$, $V=\sum_A v_A$. Put
$$
                    q_A=\sum_{B:B\cap A=\varnothing} w_{AB}-v_A .
$$
The uncut weight of a cut $J$ is
$$
              W-q(J)+2w(E[J]).                                    \tag{3}
$$
Each $q_A$ is nonnegative. Take a point of $A$ and remove $A$ from its cut. The initial cut contains no internal ordinary edge on its one side, and the payment cannot decrease. Each point load under $q$ is therefore $a=W-1$, and every intersecting family has load at most $a$. The defect is $d=2-V$, and
$$
                   b-\sum_e c_e w_e=a-rd.                          \tag{4}
$$
Indeed $\sum q_A=2W-V$ and the cost is $n-W-rV$. If the right side is positive the measure is nonzero. Every nonzero balanced measure has positive defect by the [strict expansion argument](Balanced-Row-Graphs.md#removing-all-inessential-edges) and the rational minimum of the mass program. This proves the strict assertion.

Conversely take any balanced row measure $q$ with common load $a$ and defect $d$. Use ordinary edge weights at least $\max(q_A,q_B)$ and set $v_A=\sum_B w_{AB}-q_A\ge0$. From any $J$ one can remove an endpoint per internal edge, losing at most $w(E[J])$ in total. Thus $q(J)-2w(E[J])\le a$ with equality at every point. Divide all weights by the common minimum $W-a$, choosing the initial weights large enough to make this positive. This recovers (1) with row measure $q/(W-a)$. Consequently the sign of (4) detects exactly the strict balanced graph test.

## Choosing the smallest correction

For given nonzero $q$, minimizing $W$ in the converse is a covering problem. Require
$$
 \sum_{B:B\cap A=\varnothing} w_{AB}\ge q_A,\qquad
       2 w(E[J])\ge q(J)-a\quad(J\subseteq\mathcal L),\qquad w\ge0.
                                                                    \tag{5}
$$
These are necessary and sufficient by (3), and $W\ge\frac12\sum q_A=a+d/2$. When $a>rd$, the best strict margin in (4) for this ray is exactly
$$
             \frac{a-rd}{\min W-a}.
$$
One may use any available upper bound for (5). A graph with balanced labels, minimum degree at least two and unit vertex weights gives one by placing unit weights on its edges and summing over equal labels. The correction then agrees with the [critical graph flow](Boolean-Flow-Prices.md#from-a-critical-graph-to-unit-edges).

In particular a strict certificate with no edges at $\infty$ exists precisely when some strict balanced measure has (5) with $W=a+d/2$. This last condition forces all degree inequalities to be equalities. It includes the odd cycles. The condition can fail on a prescribed support. With four disjoint singleton rows of weight one every pair in (5) needs weight at least $1/2$, giving $W\ge3$ instead of $a+d/2=2$.

## A question independent of the fold

For $r=k-1$ every ordinary edge costs the number of uncovered points less one, and every edge to the extra vertex costs one plus the excess size of its row over $k$. The target is strictly below $h+1$. The universal question is whether the triangle value can always be improved. A failure would already give exact equality on every edge in (2). There the remaining obstruction is the integrality of this common cut representation. Neither a choice of unrelated cuts for the different triangles nor tests on individual edge lengths resolve it.
