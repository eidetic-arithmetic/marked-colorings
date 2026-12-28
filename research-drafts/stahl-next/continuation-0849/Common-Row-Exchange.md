# Further exchanges with tight sites

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the common-row optimization, the Hall witnesses and the large common-list bound.

Use the notation and the same saturated solutions as in [the tight-components argument](Tight-Components.md#selecting-the-coloring). Optimize the number of genuine nonstars first. Saturating a support to a maximal intersecting family cannot destroy an already empty common intersection. A full star is available at every point after sufficiently large padding as before.

## A prescribed pivot cannot be exceptional

Suppose $c$ is a nonstar and $j\in X$, $|X|=k+1$, and $c$ occurs on every facet $X-x$ for $x\ne j$. Their intersection is exactly $\{j\}$. A disconnected graph of $c$ off $j$ would force a second common point of all members of $c$ containing $j$. Thus the tight graph is connected. This applies to the direction of a single missing facet and to every point of any row on whose facets $c$ is common. No choice of the point weights is needed.

## Both points can be required in a witness

Suppose the tight graph of $c$ off $j$ is separated by $i$. Put $\mathcal A=\mathcal F_c\setminus\mathcal S_i$. This family avoids $i,j$, and $\mathcal F_c=F_i(\mathcal A)$. The common intersection of all the through-$i$ members of $c$ is exactly $\{i\}$. Indeed for any $\ell\ne i,j$ choose a $j$-site containing $\ell$ but omitting $i$. It is disjoint from some member of the part distinguished by $i$, which therefore contains $i$ but not $\ell$. All members of this part omit $j$.

**The sites in $\mathcal A$ are connected via tight witnesses containing both $i,j$.** Otherwise let $\mathcal A_1,\mathcal A_2$ be two nonempty parts with no such witness across them. Replace $F_i(\mathcal A)$ and one full $j$-star by $F_j(\mathcal A_1)$ and $F_i(\mathcal A_2)$. At sites containing neither point the total is unchanged. At $i$-sites avoiding $j$ it can only increase. At $j$-sites avoiding $i$ it drops only on sites disjoint from a member of $\mathcal A_1$, all slack by the separating property. At sites containing both points it drops only at a common disjoint witness across the parts, all slack by hypothesis. Both $F_i(\mathcal A_\ell)$ contain all the old through-$i$ members and a member avoiding $i$, so both have empty common intersection. The same holds for $F_j(\mathcal A_1)$ by transposition. This contradicts the first optimization.

## An exact optimization for a single name

Write $\mathcal R_c$ for the tight sites of $c$. A single support can be replaced by **any** intersecting family containing $\mathcal R_c$ before saturation. Every old occurrence lost in that operation is slack. In particular this is allowed at the first optimum whenever the replacement is a genuine nonstar.

For $1\le t<k$, call a row $X$ of size $k+t$ common for $c$ when all its $k$-subsets carry $c$. Let
$$
 \mathcal L_{c,t}=\{X: |X|=k+t,\ |X\cap S|\ge t+1\ \text{for every }S\in\mathcal R_c\}.
$$
Given nonnegative weights on these rows, maximize the total weighted number of common occurrences over all names as a second objective. This second objective can be used for any fixed $t$. If it varies with the sites, it need not preserve the earlier conclusion about weight order on ground points.

**At an optimum the common rows of each name $c$ form a maximum-weight $(2t+1)$-intersecting subfamily of $\mathcal L_{c,t}$.** Indeed two rows can have all their $k$-subsets in one intersecting family precisely when they share at least $2t+1$ points. Otherwise the shared points can be covered by deleting at most $t$ points on each side. Compatibility with a given tight site is precisely the stated $t+1$ condition. For any nonempty such subfamily take all the $k$-subsets of the rows together with $\mathcal R_c$. This replacement has empty common intersection, even from one row. Its saturation can only add common occurrences. For a full star $\mathcal L_{c,t}$ is therefore empty by the first objective. For a nonstar the claim follows from the second objective.

In particular with unit weights, if $\mathcal U\subseteq\mathcal L_{c,t}$ consists of rows pairwise meeting in at least $2t+1$ points and currently not common, at least $|\mathcal U|$ current common rows meet some member in at most $2t$ points. This is ordinary independent-set exchange. Maximizing just on a prescribed $(2t+1)$-intersecting family instead makes membership of every row in that family as a common row depend exactly on the tight-site test. This last version requires choosing the objective for the prescribed family.

### Facets and the first failed partial extension

Take $t=1$ and unit weights. Suppose at least one facet of $X$ carries $c$ and $D=\{i\in X:c\notin P_{X-i}\}$ is nonempty. Then at least one of the following holds.

* Some tight site carrying $c$ is disjoint from a missing facet.
* A row $W$ with $c$ common meets $X$ in exactly two points of $D$.

In fact any common $W$ meets every active facet in at least two points. If $X$ belongs to $\mathcal L_{c,1}$, the exchange theorem gives a common $W$ meeting it at most twice. Both shared points must belong to $D$. Conversely such a $W$ is exactly a common occurrence destroyed by deleting the old occurrences disjoint from a missing facet. Its two facets omitting one shared point are both deleted.

Thus a single missing facet has a tight disjoint witness in all widths. More generally, for a family of partial rows pairwise meeting at least three times, after excluding those with a tight disjoint witness, the second alternative can be witnessed **injectively** by common rows. Apply the preceding exchange inequality to every subfamily and use Hall's theorem.

### Several directions at one site

Let $K$ be a site missing $c$. Write $I$ for all $i\notin K$ such that $K+i$ has just this one missing facet for $c$. If $I\ne\varnothing$, a tight $V$ disjoint from $K$ carries $c$. Every such $V$ contains $I$. Moreover on every extension $W=V+p$ the label $c$ misses all facets $W-i$ for $i\in I$. Indeed $W$ meets $K$ in at most one point. For each $i$ choose $a\in K$ with $K-a$ disjoint from $W$. Then $W-i$ is disjoint from $K-a+i$ carrying $c$.

In width two take any complementary middle palettes respecting the saturated sites. A high $W$ as above has at least $|I|$ common names. To see this, $c$ alone accounts for $|I|-1$ duplicated omissions among the sets $P_W\setminus P_{W-z}$, in addition to the usual lower bound one. If $|I|\ge2$, it follows that either there is such a high with several common names, or all extensions of $V$ are low.

Here is a bound in the latter case. Put $m=k+1$, $r=m+1$ and let $H$ be the largest common count among the highs. Write $U=\bar V$ and $X_a=U-a$ for the $r$ highs. Let $D_a=P_{V+a}\setminus P_V$. These $D_a$ meet pairwise, since $P_{X_a}\cap P_{X_b}$ contains the common site palette and the high bounds imply $|D_a\cap D_b|\ge1$. Their total intersection is empty. Otherwise a name could be added to the tight site $V$ as every disjoint site lies inside some $X_a$, contradicting maximality of the name.

Let $p$ be the least number of the $D_a$ with empty intersection. Then $p\ge3$. Take a set $J$ of $p$ such indices. For each name $d$ in the union put $I_d=\{a:d\in D_a\}$, $q_d=|I_d\cap J|$. Thus $q_d\le p-1$. At $X_a$ a name $d\notin D_a$ in the union is active and missing on every facet $X_a-b$ with $b\in I_d$. By counting duplicated omissions at the highs indexed by $J$ we have
$$
                      p(H-1)\ge \sum_d (p-q_d)(|I_d|-1).
$$
For each $a\in J$ a different name covers $J-a$ by minimality. Their contributions from the points in $J$ alone are at least $p(p-2)$. Each point $v$ outside $J$ occurs in at least $p-1$ sets $I_d$ with $q_d>0$. Indeed otherwise, choosing a point of $J$ missing from each such set and extending the choices to a $(p-2)$-subset of $J$, no $I_d$ would cover it together with $v$. This contradicts minimality of $p$. Each outside incidence counted this way contributes at least one in addition to the preceding count. We have used only terms with $q_d\ge1$, so the initial $-1$ in each such term is already accounted for. Thus
$$
           p(H-1)\ge p(p-2)+(r-p)(p-1)=(p-1)r-p,
           \qquad H\ge (1-1/p)r\ge 2r/3.
$$
The last constant is sharp for the abstract incidence count when $r$ is divisible by three. Divide the indices evenly into three blocks and let the $I_d$ be their three pairwise unions.

In particular if the maximum common count is below $2(m+1)/3$, every tight site has a high extension and every set $I$ of simple directions above has size at most $H$.

These statements provide exchange obstructions at the chosen optimum. They do not bound $H$ from above or exclude the remaining cases.
