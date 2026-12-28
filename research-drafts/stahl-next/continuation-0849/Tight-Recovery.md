# Recovering witnesses only from tight occurrences

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the covering and recovery arguments.

Use the first optimization of [the tight-components argument](Tight-Components.md#selecting-the-coloring), maximizing the number of true nonstars after adding sufficiently many stars. Write $\mathcal R_c$ for the tight sites carrying $c$.

For a point $i$, a nonstar $c$ and an intersecting family $\mathcal A$ avoiding $i$, define
$$
  \Gamma_i(\mathcal A)=\{U:i\in U,\ U\text{ tight},\
                             U\cap A=\varnothing\text{ for some }A\in\mathcal A\}.
$$
Write $\Gamma_i(S)$ for a single site. Put $\mathcal A_c=\mathcal F_c\setminus\mathcal S_i$ and $\mathcal B_c=\mathcal R_c\setminus\mathcal S_i$. Maximality means $\mathcal F_c=F_i(\mathcal A_c)$. In particular $\Gamma_i(\mathcal A_c)$ consists precisely of the tight $i$-sites **missing** $c$. The other sites through $i$ with $c$ need no new protection when shrinking $\mathcal A_c$.

## A covering constraint on every site avoiding the point

If $\mathcal R_c$ has empty common intersection, then for every $i$ and every $k$-site $S$ avoiding $i$ one has the following alternative.

1. A tight $i$-site carrying $c$ is disjoint from $S$.
2. There is a tight $i$-site disjoint from both $S$ and a **tight** $T$ carrying $c$ and avoiding $i$.

Suppose both fail. Use $F_i(\mathcal B_c)$ and $F_i(\{S\})$ in place of $c$ and one full $i$-star. Both are genuine nonstars. The first includes $\mathcal R_c$, and the second is the usual one-exception family. On sites avoiding $i$ every loss is at most one and occurs only on a slack site. At $i$-sites the old two names cover once or twice. At a tight $i$-site carrying $c$ both new names are present by (1) failing. A tight $i$-site missing $c$ cannot be missed by both new names by (2) failing. The other $i$-sites lose at most one, since the first new name retains all old through-$i$ occurrences of $c$. Saturating gives an extra nonstar, a contradiction.

In particular, if $S$ itself carries $c$, the second conclusion is mandatory for **every** $i$ off $S$, even when $S$ is slack. Thus for a slack $S$ we get a different tight $T$ at distance at most $h$ with a common tight disjoint witness through the prescribed point. More generally the first conclusion is mandatory if all the tight $c$-sites avoiding $i$ are at distance greater than $h$ from $S$.

This alternative applies also to $S$ not carrying $c$. In graph terms the projection of $c$ to tight $i$-sites and tight non-$i$-sites covers the entire opposite layer by these one-step and two-step tests.

## When all tight occurrences use a point

If $\mathcal R_c\subseteq\mathcal S_i$, **every two distinct members of $\mathcal A_c$ have a common tight disjoint $i$-site**. Otherwise use the two corresponding one-exception families in place of $c$ and a full $i$-star. The through-$i$ losses occur only one at a time on common neighbors, and every old occurrence off $i$ is slack. In particular $\mathcal A_c$ has diameter at most $h$.

A stronger version uses any one $B\in\mathcal A_c$ and any $S$ avoiding $i$. If $S$ has no tight disjoint $i$-site carrying $c$, then $S,B$ have a common tight disjoint $i$-site. Indeed use $F_i(\{S\})$ and $F_i(\{B\})$. The latter retains every old through-$i$ occurrence, so the same argument applies. For $k\ge h+2$ the diameter bound gives that $c$ is common on every $B+i$, by the criterion with intersections of size at least two.

## At most one common point on the tight sites

Suppose $k\ge h+2$ and $2(k-h-2)>h$, including $h=2$, $k\ge6$. Then for each nonstar $\mathcal R_c$ is nonempty and has **at most one** common point.

Otherwise take distinct $i,j$ common to all of $\mathcal R_c$ (vacuously if empty). Both $\mathcal A_c$ off $i$ and the analogous family off $j$ have diameter at most $h$. Fix $S\in\mathcal A_c$ off $i$. Choose two $(h+1)$-subsets $D,D'$ of $S-j$ with the smallest possible intersection, of size at most $\max(0,2h+3-k)$. Any $k$-set through $i$ containing $D$ or $D'$ meets every member of $\mathcal A_c$, by the diameter bound. Hence it carries $c$ by maximality.

Complete $\{i\}\cup D$ and $\{i\}\cup D'$ to $k$-sets avoiding $j$, without any further mutual intersection. This is possible since the ground set without $j$ has size at least $2k-1$, and the union of the prescribed sets can be supplemented from outside it. The two resulting sites off $j$ carrying $c$ have distance at least
$$
             k-1-\max(0,2h+3-k)=\min(k-1,2(k-h-2))>h ,
$$
a contradiction.

For the covering constraint the estimate only uses that certain individual replacements would increase the number of nonstars. The argument neither assumes nor establishes that the witnesses for different $i$ are distinct.

## Removing slack vertices from the paths

A stronger result holds whenever the intersection of the members of $c$ through $i$ is just $\{i\}$. For **every**
$$
                     \mathcal B_c\subseteq \mathcal A\subseteq\mathcal A_c
$$
the graph on $\mathcal A$ joining two sites by a common tight disjoint $i$-site is connected if nonempty. In particular, if there are tight sites of $c$ off $i$, they alone induce a connected graph, and every other vertex attaches directly to it. If there are none, every two vertices have a common tight witness.

Indeed a nontrivial partition $\mathcal A=\mathcal A_1\sqcup\mathcal A_2$ without such a witness across it permits $F_i(\mathcal A_1)$ and $F_i(\mathcal A_2)$ to replace $c$ and a full $i$-star. Both new families include all the old through-$i$ members of $c$ and one further member avoiding $i$. Thus both are nonstars. Removed sites off $i$ were slack, and at $i$-sites every loss occurs at a common disjoint witness as before.

### Simultaneous paths at a repeated single omission

Suppose a name $c$ is absent at $K$, but at each of $K+x$ and $K+y$ with $x\ne y$ it occurs on every facet other than $K$. Use the secondary objective maximizing all common rows and take a tight disjoint witness $V$ for $K$. The name $c$ is a nonstar and the intersection of its through-$i$ sites is exactly $\{i\}$ for **each** $i\in K+x+y$. For $i=x,y$ this follows at once by intersecting all the indicated active facets of the corresponding row. For $i\in K$, the active through-$i$ facets from the two rows intersect in $\{i,x\}\cap\{i,y\}$.

For each $i\in K$ one can now walk from $K-i+x$ to $V$ inside the name $c$ avoiding $i$ with **every intermediate site tight** and **every step via a tight disjoint witness containing $i$**. The same works from $K-i+y$. Indeed the start may be adjoined to the tight graph by the last result, and $V$ avoids $i$. The endpoints meet just in the indicated outside point, so there must be at least $\lceil(k-1)/h\rceil$ steps in every one of these directions. In width two the visible supports and the witnesses therefore force long chains of tight sites even if the two initial rows have slack facets.
