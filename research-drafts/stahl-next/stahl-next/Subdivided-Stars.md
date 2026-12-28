# A complete weight calculation on subdivided stars

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Paired cuts](Rooted-Crossings.md#the-paired-deletion-test) · [Critical facets](Weighted-Branches.md#a-best-certificate-is-a-critical-facet) · [Tree replacements](Tree-Exchange.md#a-tree-at-a-vertex)

**For every $k\ge5$ and every fixed width $h\ge3$ there are partial low lists admitting the optimal ratio $k$ on their rows, on which the minimum integral defect of any proof with ratio above $k-1$ is $\lceil k/2\rceil$. Except at $(k,h)=(6,3)$ these lists admit only one nonzero balanced weighting up to scale.** This holds even when all disjoint pairs among the listed rows can be used. The optimal weights are relatively prime. The disjointness graph is a weighted critical facet-graph attaining the upper bound $2d-1$ on degree at defect $d$. These statements concern the prescribed support. Completing the low list, including adding other $k$-sets, can change the available proofs.

We first determine the whole cone for an arbitrary terminal graph.

## Exact reduction to two terminal weights

Use the [fan of exchange paths](Rooted-Crossings.md#many-exchange-paths-from-the-same-root) without imposing a terminal weight in advance. The root is a $k$-set $X$. On arm $i$ write
$$
      X=S_{i0},\ S_{i1},\ \ldots,\ S_{ir_i}=B_i,\qquad
      O_{it}=N\setminus(S_{i,t-1}\cup S_{it})\quad (1\le t\le r_i).
$$
Each step exchanges a point of $X$ for one outside it with no repetition along that arm. The rows are the root, the new sites $S_{it}$ and the complementary rows $O_{it}$. Assume that the full disjointness graph consists of these subdivided arms $S_{i,t-1},O_{it},S_{it}$ and the edges of a graph $G$ on their terminal sites. In particular rows other than the root are indexed separately and no extra conflicts are assumed. We will verify these hypotheses for distinct sets in the examples.

Write $\alpha(v)$ for the maximum weight of an independent set of $G$ at nonnegative weights $v_i$, and $I_x=\{i:x\in B_i\}$. The following data give **all** nonnegative weights making every point star maximum.
$$
\begin{aligned}
 &0\le u_i\le v_i,\qquad c_i=v_i-u_i,\\
 &v(I_x)=\alpha(v)\quad(x\in X),\qquad
       u(I_y)=\alpha(u)\quad(y\notin X),\\
 &b_X=\alpha(u)+\sum_i c_i-\alpha(v)\ge0 .
\end{aligned}                                                       \tag{1}
$$
Give the root weight $b_X$, each $O_{it}$ weight $c_i$, each nonterminal $S_{it}$ with $t>0$ weight $c_i$, and $B_i$ weight $v_i$. With $C=\sum_i r_i c_i$,
$$
                 a=C+\alpha(u),\qquad d=\sum_i v_i-\alpha(v)-\alpha(u).
                                                                    \tag{2}
$$

**Proof.** Start with arbitrary such row weights, writing $s_{it}$ on the new sites and $c_{it}$ on the complementary rows. Set $C=\sum c_{it}$. For any compatible choice $J$ of sites including the option of choosing the root, the greatest attainable weight with exactly those sites is $C$ plus
$$
          b(J)-\sum_{it:\,J\cap\{S_{i,t-1},S_{it}\}\ne\varnothing} c_{it}.     \tag{3}
$$
One takes all complementary rows available. Every point star has precisely this form because $O_{it}$ is the full complement of the union. In particular every point star attains the maximum of (3).

Without the root a tail on arm $i$ starting at $t$ has gain
$$
                p_{it}=\sum_{j=t}^{r_i}(s_{ij}-c_{ij}).
$$
Each such tail occurs in an exterior point star, for the point introduced at step $t$. In that star we may drop this tail or change its length while keeping its terminal. Thus for each $i$ all $p_{it}$ equal a common $u_i\ge0$. This forces $s_{it}=c_{it}$ internally and $s_{i,r_i}=c_{i,r_i}+u_i$. An interval of selected sites not reaching the terminal costs its following $c$ in (3), so without the root the greatest gain is exactly $\alpha(u)$. Exterior point stars now give the $u$ equations in (1).

With the root chosen, occupying every site down an arm gives gain $u_i$ beyond the root weight. A proper initial segment, possibly empty, costs the first missing site's $c_{it}$ instead. In a root point star each arm is full or a proper initial segment. Every first missing position occurs in some root point star, witnessed by the deleted point. Changing one such initial segment to any other proper initial segment is allowed. Maximality forces all $c_{it}$ on the arm to coincide at $c_i$.

The maximum gain with the root is now
$$
                b_X-\sum_i c_i+\alpha(v),\qquad v_i=c_i+u_i.
$$
Indeed an arm without its terminal loses at least $c_i$, with equality on an initial segment. An arm with its terminal gains at most $u_i$, with equality on the full arm. Equality of the two maxima and optimality at the root points give the remaining equations. The same calculation proves sufficiency. Counting all the weights gives (2).

## One ray, with arbitrarily large defect

Take the [odd cycle construction](Rooted-Crossings.md#the-sharp-change-at-three-spare-points) on $s=2l+1$ arms for $k=s$ or $s+1$ and $h\ge3$. Use the version with three extra exterior points at odd ranks and four at even ranks. We check all disjointness edges.

* Two complementary rows meet since each has size $k+h-1>n/2$. Two sites can be disjoint only at neighboring terminals, by the last deletion rule. The root meets every site.
* A complementary row is disjoint from a site precisely when its high union contains that site. On the same arm only its two incident sites qualify, by counting inserted and deleted points. The root qualifies only at the first step.
* A positive-length prefix on arm $i$ contains $y_i$. The first union on another arm $j$ has only $y_j$ outside the root. If a later union on $j$ contains $y_i$, then $i=j+2u$ for some $1\le u\le l-1$. The prefix on $i$ still contains $x_{j-1}$, since $i+2(l-u)=j-1$ cyclically. But the first deletion on $j$ already removed $x_{j-1}$. This also shows that positive-length prefixes of different arms cannot coincide. The same argument distinguishes their high unions after the first step, and first unions are distinct by construction.

Thus the terminal graph is exactly the odd cycle. Each of the distinguished $x_i$ picks one of its $s$ maximum independent sets, covering all of them. The same holds for the $y_i$. Equality on all these sets forces $v_i=v$ constant and $u_i=u$ constant. Indeed the sets are consecutive windows of length $l$ in the cyclic order of step two. Equality on successive windows equates entries $l$ steps apart and $\gcd(l,s)=1$.

At odd rank the extra exterior stars have total size $s<3l$. At even rank they have total size $3l+2$ since $l$ terminals need one extra exterior point and $l+1$ need two. For $l>2$ this is less than $4l$. Any unused exterior point also gives a star smaller than $l$. In each of these cases the exterior equations force $u=0$. Consequently (1) gives precisely
$$
         b_X=(l+1)v,\qquad s_{it}=c_{it}=v,\qquad
         a=k(l+1)v,\qquad d=(l+1)v .
$$
Here $\sum_i r_i=k(l+1)$ by counting each root point on the $l+1$ arms deleting it. All these weights work by (1). This proves uniqueness and the claimed minimum integral defect in these cases.

At $(k,h)=(6,3)$ the four extra exterior stars all have size two. Here (1) allows $v=c+u$ with arbitrary $c,u\ge0$. The root has weight $3c$ and all nonterminal rows except the root have weight $c$. Equations (2) give $a=18c+2u$ and $d=3c+u$. Thus $a>5d$ holds exactly when $c>u$. For integral weights this requires $c\ge1$, so the minimum defect is still three, attained with $c=1,u=0$. Only this last ray attains ratio six.

These bounds also control graphs allowing repetitions or omitting some of the disjointness edges. Add all such edges and merge repeated labels by adding weights. Every maximum point column remains maximum.

## Criticality and the facet

Use $v=1,u=0$. For the facet argument we may always add an unused exterior point, keeping the abstract graph and the weight vector unchanged. This gives the uniqueness case of (1) even for the exceptional parameters. All row weights are positive. If the incidence vectors of maximum independent sets failed to span an affine hyperplane, we could perturb the weights in a direction independent of the weight vector, keeping all maxima tied. A sufficiently small perturbation retains positivity and keeps every other independent set strictly below them, contradicting uniqueness. Thus this inequality defines a facet.

For criticality number the vertices of arm $i$ from position zero at the root to $2r_i$ at the terminal. With the root absent, each arm contributes at most $r_i$, attainable without using any terminal. With the root present the contribution beyond the root is $r_i$ with the terminal chosen and $r_i-1$ without. More precisely these numbers are the maxima for the indicated endpoint choices. Thus removing a rim edge increases the total optimum by one, by using $l+1$ terminals with the root. For an arm edge between $j$ and $j+1$ there are two cases.

* If $j$ is odd, omit the root. Cutting the path of $2r_i$ remaining vertices at that edge gives two odd lengths, gaining one on that arm. All other terminals can be avoided.
* If $j$ is even, take the root and avoid this terminal, choosing $l$ other terminals independently on the rim. At $j=0$ the whole string from 1 to $2r_i-1$ is now available. At any other even $j$ the available string from 2 to $2r_i-1$ splits into two odd lengths. In either case the gain is one.

Hence the weighted graph is critical. Its root degree is $2l+1=2d-1$, attaining [the Lipták–Lovász bound](Weighted-Branches.md#a-best-certificate-is-a-critical-facet).

## Consequence for the general problem

The unbounded defect here is forced even at the strict threshold on these rows. It is not a lower bound on the minimum defect for a full cut. At two spare points, the [matching argument](Rooted-Crossings.md#many-exchange-paths-from-the-same-root) instead gives a single successful path in any such fan with all root stars maximum for its terminal weights. With more points, the reduction (1) uses a common family of terminal sets in two separate weighted tests. One can change the graph or seek interactions of several roots without imposing a fixed defect.

[The verifier](rooted_crossings.py) builds the full disjointness graph of these examples, checks that it has only the asserted edges and tests the rank of the equalities on maximum independent sets on small instances.
