# An exact test by common minimum cuts on the Boolean cube

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Balanced graphs](Balanced-Row-Graphs.md#the-price-test) · [Cuts on the middle layer](Signing-Costs.md#three-is-the-strict-threshold) · [Weighted single steps](Weighted-Cuts.md#the-linear-alternative)

Let $n=2k+h$, $h\ge1$. Choose the low side of every complementary pair in the band $k\le |S|\le n-k$ of $N=[n]$, with all $k$-sets low. Call the low collection $\mathcal L$. A signing $f$ on the whole Boolean cube takes values zero and one and satisfies $f(\bar S)=1-f(S)$. Here $\bar S=N\setminus S$. We do **not** require the signings in the minimum cut test to be increasing.

## The cube optimization

Put nonnegative weights $w$ on the unit cube edges, written upward $A\to A+i$. Require equal weights on complementary edges. For a vertex write
$$
            b(A)=\operatorname{out}_w(A)-\operatorname{in}_w(A),
            \qquad b(\bar A)=-b(A).
$$
Require $b(A)\ge0$ on $\mathcal L$ and zero outside the band except at $\varnothing,N$. Put
$$
             c=b(\varnothing),\qquad T=\sum_{A\in\mathcal L}b(A).
$$
The cost of a signing is the sum of weights of the edges on which it changes. Require that

* for each $i$ the total weight in direction $i$ is $1+c$,
* every signing has cost at least $1+c$.

Thus the point signings are all minimizers. The normalization fixes the difference between their cost and the outflow at the empty vertex. Neither $c$ nor the edge weights need be bounded in the optimization.

**Theorem.** With $\rho$ the best load-to-defect ratio of a balanced graph of low sets,
$$
                       \max_w T=2\rho+1.                           \tag{1}
$$
The maximum is attained with rational weights. The strict obstruction to a rational saving in residue $r$ is $T>2r+1$. At $r=k-1$ the required bound is equivalently
$$
 \sum_{\varnothing\ne A\ne N}\min(\operatorname{in}_w(A),\operatorname{out}_w(A))
                            -(n-1)c < h+1.                         \tag{2}
$$
Indeed the sum of all edge weights is $n(1+c)$ and the sum of positive divergences is $T+c$. The left side of (2) is $n-T$.

### From weights to a graph

For any increasing signing $f$ the cost telescopes. Since $f(\varnothing)=0$, it equals
$$
           -\sum_A b(A)f(A)=c+T-2\sum_{A\in\mathcal L}b(A)f(A).
                                                                    \tag{3}
$$
Each point therefore has load $(T-1)/2$ in the nonnegative row measure $b|_{\mathcal L}$. Every intersecting selection of low rows extends to an increasing signing by taking a maximal intersecting family on $2^N$. Its weight is at most $(T-1)/2$ by (3). Conversely these two conclusions make the row measure balanced with defect one. The upper bound in (1) follows by the [linear alternative](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question).

### From a critical graph to unit edges

Let a connected $\alpha$-critical graph $G$ have $v$ vertices, $e$ edges, independence number $a$ and positive defect $d=v-2a$, with balanced low labels $A_j$. Such a graph can be chosen at the optimum by [removing inessential edges](Balanced-Row-Graphs.md#removing-all-inessential-edges). In particular every degree is at least two. We construct weights with
$$
                  c=(e-v)/d,\qquad T=v/d.                          \tag{4}
$$

An instruction sending weight $q$ from a set to a larger one means to use any increasing path of unit edges with that weight and to average the result with its complemented reversal. Interior vertices have zero net divergence from the path. Use two kinds of instructions.

1. On each graph edge $ij$ send one unit from $A_i$ to $\bar A_j$. These are properly nested by disjointness and because complements cannot both be low. The symmetrization includes the other orientation.
2. For each $j$ send $\deg_G(j)-2$ units from $\varnothing$ to $A_j$.

Before normalization this puts divergence one at each low row with repetitions counted. At vertex $j$ the two contributions are $\deg_G(j)/2$ and $-(\deg_G(j)-2)/2$. The empty outflow is $e-v$.

Reverse any test signing globally if necessary to have $f(\varnothing)=0$. Put $J=\{j:f(A_j)=1\}$. On each path count just whether the endpoints disagree. The resulting lower bound on the cost is
$$
 \sum_{ij\in E(G)} [\, [i\in J]=[j\in J]\,]
       +\sum_{j\in J}(\deg_G(j)-2)
       =e-2|J|+2|E(G[J])|\ \ge\ e-2a.
$$
The last inequality follows by deleting one endpoint per edge of $G[J]$. A point signing attains equality since it selects an independent set of size $a$ and changes at most once per path. Divide by $d$. The common minimum is now $(e-2a)/d=1+c$, proving (4) and (1).

The correction in (4) is zero on an odd cycle. It is unchanged when an edge is replaced by a path of odd length, since $e-v$ and $d$ are unchanged. For a subdivision of $K_4$ at defect two it is one. It is the correction for this construction, with no assertion that it is the smallest possible.

### Every balanced row measure can be lifted

There is a second proof which preserves even a prescribed real row measure of defect one. Give its low sets the prescribed divergence, their complements the negative divergence and every other vertex zero. Route these signed amounts on the cube, initially allowing negative edge weights. For example send each low amount from its set to its complement along any undirected path, giving a backward use negative sign. Symmetrize under complementary reversal.

For the resulting weights the increasing tests already have the correct bounds by (3) with $c=0$. Now add a common mass $c$ of uniformly weighted maximal chains from $\varnothing$ to $N$. This adds exactly $c$ to every increasing cost and gives positive increments on every edge. For any signing, globally reversed to start at zero, every chain costs at least one per unit. If the signing is not increasing there is a falling edge, which occurs on some chains. Each such chain costs at least three per unit. Since there are finitely many signings and edges, a sufficiently large $c$ makes the weights nonnegative and gives every signing cost at least $1+c$. No band divergence changed.

For an explicit choice use shortest paths in the signed routing, so the sum of absolute weights is at most $nT$. Each edge belongs to a fraction at least $1/D$ of the chains, where
$$
             D=n\binom{n-1}{\lfloor(n-1)/2\rfloor}.
$$
Thus $c=D(nT+1)$ suffices. It adds at least $nT+1$ per edge and any test starting at zero with a fall costs at least $-nT+c+2c/D\ge 1+c$ after the addition.

This explains why the endpoint normalization matters. It permits enforcing the full signing test, retaining exactly the row measure and using only edges that change a single point.

## The Hamming formulation has no relaxation at the two endpoints

There is a matching statement for the palette side. Fix $t>1$. Give points positive weights $u_i$ of sum $U$ and signings nonnegative masses $z_f$ of sum $U-t$. Seek real heights $F$ with
$$
  F(\varnothing)=0,\quad F(N)=t,\quad F(A)\le (t-1)/2\quad(A\in\mathcal L)
$$
and impose only
$$
 \sum_f z_f |f(A+i)-f(A)|\ \le\ u_i-F(A+i)+F(A)                  \tag{5}
$$
on every edge of the full cube.

**Every inequality in (5) is an equality.** After reversing individual signings to start at zero, every positive-mass signing is increasing and necessarily
$$
                     F(A)=u(A)-\sum_f z_f f(A).
$$
Indeed sum (5) along any maximal chain. The right side is $U-t$, and the left side is at least this since each signing changes at least once. Every edge occurs on such a chain. Every positive-mass signing changes just once on every chain, proving the assertion. Complementary heights now sum to $t$ automatically.

Thus the least possible $t$ over the reals is $2\rho+1$. For necessity integrate (5) against $w$ in the cube optimization. The left side is at least $(1+c)(U-t)$ and the right side at most $(1+c)U-ct-T$, giving $t\ge T$. For sufficiency use the [dual of the balanced measure program](Balanced-Row-Graphs.md#a-linear-alternative-and-the-integrality-question) of value $\beta=2+1/\rho$. At $t\ge 2\rho+1$ multiply the optimal dual point by $t/\beta\le(t-1)/2$, extend each family to a maximal intersecting family, and add point stars with their point weights to make the latter positive. The resulting heights give (5).

At $t=2r+1$ **integral** point and signing masses give exactly the marked saving problem on this cut. Thus (5) keeps the distinction between real and integral feasibility while using only local distances and the two endpoint values. The maximum in (1) tests the real problem. To prove the unrestricted theorem this way it would suffice to force (2) for every cut at the last residue. If (2) fails, the remaining question is integer feasibility of (5) at $t=2k-1$.

## Signed comparisons in arbitrary layers

A convenient construction uses a finite signed graph of comparison requests, as in the [middle-layer rule](Signing-Costs.md#comparisons-can-be-made-on-any-pairs). Give each vertex $v$ any subset $X_v$ of $N$. Let $R$ be the minimum weight of violated requests over all bit assignments. Require that all point assignments attain $R$. On an agreement edge $vw$ choose a shortest cube path from $X_v$ to $X_w$, and on a disagreement edge one from $X_v$ to $\bar X_w$.

Put the request weight on every edge of the path, always reading cube edges upward for computing divergence. Average the resulting weights with their complementary reversal. Every point cost is $R$ since each differing point moves once. For any signing, the cost is at least $R$ by the endpoint requests. Thus one needs only to check the **net** divergences. Let $c$ be the outflow at the empty vertex before normalization. If $c<R$, the divergence signs and zero conditions hold, and
$$
                    T>(2r+1)(R-c),                              \tag{6}
$$
there is a strict certificate. Divide by $R-c$ to see this.

For example an interior local minimum of the set size on a path contributes twice the edge weight as positive divergence before symmetrization, and a local maximum twice that weight as negative divergence. Monotone portions contribute only at their endpoints. Opposite contributions may cancel even across different paths. Conversely every feasible cube weighting is covered by the rule. Use a vertex for each complementary pair of sets, with one chosen representative. For each cube edge request agreement if the endpoints use matching choices of representatives and disagreement otherwise. The assignments are exactly the signings. Use single-edge paths and combine complementary edges. This recovers the original weights and (6).
