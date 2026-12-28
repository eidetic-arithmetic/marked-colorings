# Tight sites connecting the exceptions of a single name

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the choice of extremal coloring, the split and transposition, and the tight witness test. The two-component bound uses all splits simultaneously.

This complements [the count for individual names](Named-Overlaps.md#large-connected-families-within-one-name). The coloring here can be selected from all hypothetical savings after adding sufficiently many full point stars. The conclusion is simultaneous for all names of the selected coloring.

## Selecting the coloring

Write $n=2k+h$, $h\ge1$, $k\ge2$. Suppose some integral saving exists. Completing the marks and adding stars gives, for arbitrarily large $s$, a list assignment on the $k$-subsets of $N$ with
$$
      |N|=n,\qquad M=ns+h+1,\qquad |P_S|\ge b=ks+1,
      \qquad P_S\cap P_T=\varnothing\quad(S\cap T=\varnothing).
$$
A name is one of these $M$ colors and its support is the intersecting family of sites on which it occurs. Extend every support to a maximal intersecting family of sites. Such a support is either a full point star or has empty common intersection. Call the latter a nonstar.

Fix a sufficiently large $s$. Every such saturated solution has at least one copy of the full star at every point. In fact, with $v=\binom nk$ and $\alpha=kv/n$, the Erdős–Ko–Rado theorem and its equality case give
$$
 \sum_c(\alpha-|\mathcal F_c|)+\sum_S\rho_S
   =M\alpha-bv=\left(\frac{(h+1)k}{n}-1\right)v=:D,
   \qquad\rho_S=|P_S|-b .
$$
Each nonstar costs at least one and both sums are nonnegative. The number of nonstars is at most $D$. If $r_i$ counts full stars at $i$, then $|r_i-r_j|\le 2D$ by subtracting the two list sizes on sites differing by $i,j$. Since $\sum r_i=M-O(D)$, all $r_i=s+O_{k,h}(1)$. A site of slack $\rho_S=0$ will be called tight.

Give the points distinct real weights $w_i$. Among saturated savings at this $s$, first maximize the number of nonstars. One may use any further tie breakers invariant under permuting the ground points **separately in one name**. In particular one can next maximize
$$
        \sum_{|X|=k+1}\left|\bigcap_{x\in X} P_{X-x}\right|.
$$
This counts for each name the number of $(k+1)$-sets on whose every facet it occurs. Finally minimize $\sum_S w(S)\rho_S$ where $w(S)=\sum_{i\in S}w_i$. The component theorem uses only the first and final criteria. For the later tight witness test include the common-name sum as the second criterion.

## A graph using only tight witnesses

For a point $j$ and a nonstar $c$, use as vertices the sites of $c$ avoiding $j$. Join two vertices if some **tight site containing $j$** is disjoint from both. An edge changes at most $h$ points. The vertex set is nonempty by the nonstar condition.

**Theorem.** At the point $j$ of largest weight all these graphs are connected. At every other point, each nontrivial division of a graph's components into two parts is distinguished by a point $i$ of strictly larger weight. After ordering the two parts as $\mathcal A,\mathcal B$ the following hold.

* On the vertices of the graph, membership in $\mathcal A$ is exactly incidence with $i$.
* Every site of $c$ containing $j$ also contains $i$. In fact the sites of $c$ avoiding $i$ are precisely $\mathcal B$.
* Every tight site through $j$ disjoint from a member of $\mathcal B$ contains $i$.
* Every $j$-site avoiding $i$ is disjoint from some member of $\mathcal A$, whether tight or slack.

**For $k\ge3$ there are at most two components.** In the two-component case the distinguishing point and the order of the two parts are unique. In every rank, for fixed $c,j$ different unordered divisions require different $i$. Thus if there are $r$ components then
$$
               2^{r-1}\le 1+\#\{i:w_i>w_j\},\qquad
               2^{r-1}\le 2k .
$$
In particular one can prescribe the point of simultaneous tight connectivity before selecting the coloring. If tightness is omitted from the edge test, connectivity holds for every point simultaneously, even using the first optimization alone.

### Tight witnesses at every site

For sites avoiding $j$ write $N_j(\mathcal A)$ for the family of $j$-sites disjoint from at least one member of $\mathcal A$, and $\mathcal S_j$ for the full star. For any intersecting $\mathcal A$ avoiding $j$ put
$$
                 F_j(\mathcal A)=\mathcal A\ \cup\
                    \big(\mathcal S_j\setminus N_j(\mathcal A)\big).
$$
This is intersecting. If $\mathcal A=\{B\}$, it has empty common intersection. Indeed every point of $B$ can be avoided by a $j$-site meeting $B$, since $k\ge2$. Thus every site $B$ avoiding $j$ has a tight $j$-site disjoint from it. Otherwise replacing a full $j$-star by $F_j(\{B\})$ and saturating gives another nonstar at no loss of demand.

### Splitting a name

Partition the graph vertices into two nonempty parts $\mathcal A,\mathcal B$ with no edges across. Maximality of $c$ gives $\mathcal F_c=F_j(\mathcal A\cup\mathcal B)$. Replace $c$ and one full $j$-star by
$$
                         F_j(\mathcal A),\qquad F_j(\mathcal B).
$$
The only loss is one on $N_j(\mathcal A)\cap N_j(\mathcal B)$. Every such site is slack. The two resulting names cannot both be nonstars, as saturation would preserve their empty common intersections and violate the first optimization.

Interchange the two parts if needed and let $i$ be a common point of $F_j(\mathcal A)$. This is not $j$. Every $j$-site avoiding $i$ must be disjoint from a member of $\mathcal A$. Thus every site of $c$ containing $j$ contains $i$. Every $B\in\mathcal B$ avoids $i$, since otherwise a tight $j$-site disjoint from $B$ would avoid $i$ and join the two parts. The same argument shows that every tight $j$-site disjoint from any $B\in\mathcal B$ must contain $i$. This proves the stated incidence conditions.

### The exceptional split is a transposition

The sites of $c$ avoiding $i$ are exactly $\mathcal B$. Maximality therefore gives
$$
                      \mathcal F_c=F_i(\mathcal B).
$$
All members of $\mathcal B$ avoid both $i,j$. Consequently $F_j(\mathcal B)$ is just the image of $\mathcal F_c$ under the transposition of $i,j$. In the preceding replacement take the full $i$-star in place of $F_j(\mathcal A)$. The new supports are already maximal. The nonstar count and all intermediate tie breakers are unchanged.

This operation moves one unit of slack from each $j$-site $U$ avoiding $i$ and disjoint from some $B\in\mathcal B$ to $U-j+i$. Indeed these are exactly the $j$-sites avoiding $i$ on which the new nonstar is absent. On sites containing both or neither of $i,j$ the two total counts agree, and on the other sites the two counts are exchanged by the transposition. Each source was slack, and at least one exists by $n\ge2k+1$. Hence $w_i>w_j$ by the last optimization.

The distinguishing point determines the division by its incidence, giving the first numerical bound. For the second fix any vertex $S$ and a tight $j$-site $U$ disjoint from it. Every distinguishing point belongs either to $S$ or to $U-j$, by the first and third incidence conditions. There are at most $2k-1$ choices. Finally, in the version using all $j$-sites in the edge test, the same exceptional case would require every $j$-site disjoint from $B$ to contain $i$. A $j$-site avoiding $i$ and disjoint from $B$ always exists. This proves the unrestricted connectivity assertion.

### Why three components cannot survive

Take $k\ge3$. For each unordered division fix one distinguishing point $i$, and write $A_i$ for the nonempty proper subset of the $r$ components on its side $\mathcal A$. We use the following consequence of the split proof.
$$
   j\in U,\quad i\notin U,\quad |U|=k\quad\Longrightarrow\quad U\in N_j(\mathcal A).    \tag{1}
$$
This holds since $F_j(\mathcal A)$ lies in the $i$-star. Thus the subsets $A_i$ form an antichain. If $A_i\subseteq A_l$ for a different distinguishing point $l$, every member of $\mathcal A$ contains $l$. Take a $j$-site containing $l$ and avoiding $i$ in (1).

For $r\ge3$ consider the $r$ divisions isolating a component. Their selected sides have to be all singletons or all complements of singletons. Any mixture contains two comparable sides. If $r\ge4$, a division with at least two components on both sides now has no possible orientation.

If $r=3$, let the three distinguishing points be $i,l,p$. When the sides are all singletons, each vertex of the graph contains exactly one of these points. Every $c$-site through $j$ contains all three. Hence $\{i,l,p\}$ hits every member of $\mathcal F_c$. Extend this triple to a $k$-site avoiding $j$. Maximality puts it in the graph, a contradiction. When the sides are all pairs, each member on side $A_i$ contains $l$ or $p$. Take a $j$-site through both $l,p$ avoiding $i$ in (1).

Finally two distinguishing points for the same side would again contradict (1). The opposite side cannot give a second choice in the split proof, since $F_j(\mathcal B)$ is a transposition of a nonstar. The uniqueness assertion here includes condition (1).

When there are two components the entire graph off the distinguishing point $i$ is connected. Indeed its vertices are precisely the one component $\mathcal B$ off $j$. Even tight witnesses through **both** $i,j$ connect it, by the third incidence condition.

## Consequences for common names and distances

Let $j$ be the highest weight point, or drop tightness in what follows. Write $\mathcal A$ for the supports of $c$ off $j$. For each $S\in\mathcal A$ the following are equivalent.

1. $c$ is common to all facets of $S+j$.
2. Every member of $\mathcal A$ meets $S$ in at least two points.

Indeed $S-x+j$ fails to carry $c$ precisely if there is a disjoint witness carrying $c$, by maximality. Such a witness belongs to $\mathcal A$ and meets $S$ just in $x$. Thus every failure in (1) forces a walk from $S$ to a site at distance $k-1$ inside this **single name**, avoiding $j$, with tight $j$-witnesses on successive edges. It takes at least $\lceil(k-1)/h\rceil$ steps. In particular either the family off $j$ is 2-intersecting or it has at least $1+\lceil(k-1)/h\rceil$ members.

The proof of tight connectivity also gives an exchange of a different kind. For any $j$ and any nonempty intersecting family $\mathcal A$ off $j$, a full star can be changed to $F_j(\mathcal A)$ if all of $N_j(\mathcal A)$ has spare capacity. When splitting a preexisting $c$, just the **intersection** of the two neighborhoods needs that capacity. Individual rearrangements can therefore require strictly more slack than a simultaneous exchange.

## Relation to a Kempe exchange

For any exact lists, before saturating if desired, take a full $j$-star and any other name $c$. The graph on sites carrying exactly one of these names, joined by disjointness, is bipartite. Interchanging the names on a component preserves all demands and properness. On the side avoiding $j$ its components are precisely the components of the distance-at-most-$h$ graph on the $c$-sites there. The two-step criterion is the existence of a common disjoint $j$-site, automatic at distance at most $h$ since both sites avoid $j$. Such a witness cannot already carry $c$.

This operation cannot reduce the number of common names on **any** $(k+1)$-set $X$. If $j\notin X$ and $c$ is common, all facets lie in one component as they differ by one point. If $j\in X$ and $c$ is common, every facet except $X-j$ carries both names, so interchanging the exclusive occurrence on $X-j$ merely changes the identity of a common name. Thus maximizing the common-name sum first in exact lists also forbids a component of $c$ off $j$ that can create a new common name by this operation. For the stronger assertion with tight sites above, the first objective used is the number of true nonstars in saturated lists.

The argument does not prove tight connectivity for all points in one selected coloring. Its precise exception is the transposition just described. Nor does it rule out a saving.

## Tight witnesses for missing facets

Use the summed common-name count as the second optimization from now on. For a $(k+1)$-set $X$ write
$$
 C_X=\bigcap_{x\in X}P_{X-x},\qquad
 D_X(c)=\{x\in X:c\notin P_{X-x}\}.
$$
If $D_X(c)\subseteq\{j\}$ with $j\in X$, the name occurs on all facets of $X$ through $j$. These facets meet exactly in $j$. For a nonstar this rules out the two-part exception above at that point, so the tight graph is connected. A full star cannot be common, and a full star with missing set $\{j\}$ is the star at $j$.

**Theorem.** If $D_X(c)=\{x\}$ then some tight site disjoint from $X-x$ carries $c$. This holds for every $X,c$ in the same coloring, in every width.

More generally suppose $\varnothing\ne D_X(c)\ne X$. Either some missing facet has such a tight witness or there exists a $(k+1)$-set $Y$ with
$$
                   c\in C_Y,\qquad |Y\cap X|=2,\qquad
                            Y\cap X\subseteq D_X(c).               \tag{2}
$$
For a star the first alternative holds by the tight-witness property at every site.

For a nonstar, delete $c$ from every site disjoint from any missing facet of $X$, then add $c$ to all those missing facets. No currently active facet is deleted, since the facets of $X$ meet pairwise. The support stays intersecting and is a nonstar because it now contains every facet of $X$. If no tight site was deleted, all demands remain met. After saturation the only way to avoid increasing the common-name count is that $c$ was common on a $Y$ with a deleted facet $V$. Now $V$ meets $X$ in at most one point, hence $|Y\cap X|\le2$. Each originally active facet of $X$ meets $Y$ in at least two points since it meets every facet of $Y$. At least one such facet exists. Thus $Y\cap X$ consists of two points, neither deleted in forming any originally active facet of $X$. This gives (2) and proves both assertions.

In particular for a name missing just one facet $K=X-x$ the tight witness contains $x$. This follows from meeting every other facet of $X$. The proof also gives a different selection rule. After maximizing the number of nonstars, maximize $|C_X|$ at **one prescribed** $X$ instead. Then for this $X$ the tight witness alternative holds even when no facets are active, because loss of common names at other rows is immaterial. This last tie breaker need not be invariant under a permutation of one name. The component theorem above uses the stated invariant tie breakers.

## Multiple common names in every width-two extension

Set $h=2$, $m=k+1$, and take **any** increasing complementary extension of the selected saturated solution to the middle sets. Use the convention that $X$ is high if $|P_X|\le ms+1$. Then
$$
             \#\{X\text{ high}: |C_X|\ge2\}
                 \ \ge\ \frac{\binom{2m}{m-1}}
                  {5280m^4\big(m+1+2(m+1)\binom{m+1}2\big)}.       \tag{3}
$$
In particular the multiple-common-name alternative is forced for the unchanged lists and cut. There is no choice of a new extension in this conclusion.

Indeed at every high put $\tau_X=ms+1-|P_X|$. Counting missing facets gives the exact identity
$$
 |C_X|=1+(m-1)\tau_X+\sum_{K\subset X,\ |K|=k}\rho_K+
                 \sum_{c\in P_X}(|D_X(c)|-1)_+.                   \tag{4}
$$
If $|C_X|=1$ then every facet is tight, the high is at its cap and no name on it misses two facets.

Trim all sites to $b$ temporarily, keeping the middle palettes. Take a bad site $K$ from the [order test](Common-Labels.md#the-test-in-every-order). Either it lies under a high with multiple common names in the untrimmed solution, or there are highs $X=K+x$ and $Y=K+y$ with singleton common lists and a shared name $c$ missing at $K$. Here $K$ was already tight by (4). At each of these two highs, $c$ is missing exactly at $K$. Take a **tight** $V$ disjoint from $K$ carrying $c$ by the preceding theorem. It contains both $x,y$.

Each extension $T=V+t$ has $c$ missing at both $T-x,T-y$, as in [the exchange proof](Common-Labels.md#replacing-one-name-at-many-sites). If any such $T$ is high, it has multiple common names by (4). If all are low, consider the high sets $H_a=\bar V-a$ for $a\in\bar V$. The total contribution of the **last** term in (4) over these highs is at least $m+1$.

To see this, put $L=m+1$ and $E_a=P_{V+a}\setminus P_V$. For distinct $a,t$,
$$
 |E_a\cap E_t|=1+\tau_{H_a}+\tau_{H_t}+|P_{H_a}\cap P_{H_t}|-b\ \ge\ 1
$$
by tightness of $V$ and complementation. No name can belong to all the $E_a$. Every site disjoint from $V$ would miss it, being contained in some $H_a$, so maximality would put it on $V$. A name occurring in $d\ge2$ of the $E_a$ is active at each of the remaining $L-d$ highs $H_t$, but absent from the $d$ facets $H_t-a$ contained in the corresponding $H_a$. It contributes at least
$$
 (L-d)(d-1)\ \ge\ \frac{2}{L-1}\binom d2
$$
to the last terms in (4). Sum over names and use all $\binom L2$ pair intersections to prove the claim. This calculation applies to **every** tight $V$ with only low extensions.

For each tested site $K$, the argument needs only the $m+1$ middle extensions of $K$ and, for each of the $\binom{m+1}2$ sites disjoint from $K$, the $m+1$ extensions and their complements. In each order take this expanded list of candidates for the at most $5280m^4$ tested sites. At least one candidate is a high with multiple common names. Uniformly relabel positions. Since $\binom{2m}m\ge\binom{2m}{m-1}$ we obtain (3).

The two reasons for multiple common names involving slack and repeated losses in (4) have different effects on a cut. A saturated facet with slack keeps every middle superset large. A repeated loss can arise even with exact sizes everywhere. To use (3) one needs control of these causes together.
