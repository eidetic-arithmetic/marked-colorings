# Replacing many low sets at once

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Price and defect](Balanced-Row-Graphs.md#the-price-test) · [Exchanges on edges](Balanced-Row-Graphs.md#independent-exchanges-after-one-joint-choice) · [Branch prices](Weighted-Branches.md#a-direct-inequality-on-the-branches)

This is an exchange rule on the **vertices** of the graph. The old rows need not satisfy the new cut. The choices at different vertices are coupled only by a disjoint pair test on each old edge. Local paths can each move many points, even reusing the same points at different vertices.

## The simultaneous replacement theorem

Take a graph $G$ with independence number $a$ and positive defect $d=|V|-2a$. Give it rows $A_v\subseteq N$ disjoint on edges, each point in exactly $a$ rows. For each $v$ choose a list $E^v_0,\ldots,E^v_{l_v}$ of **low** sets in the target band. Require the following.

* Every consecutive union is high in the band.
* Points in $A_v$ occur throughout. For each point outside $A_v$ the indices where it is **absent** form a nonempty interval.
* On each edge $vw$ there are indices $i,j$ with $E^v_i\cap E^w_j=\varnothing$.

Then there is a balanced graph of low sets with
$$
                  a'=a+\sum_v l_v,\qquad d'=d.                   \tag{1}
$$
In particular $a+\sum_v l_v>rd$ excludes all marked savings for the target cut. For an unchanged row use $l_v=0$ and $E^v_0=A_v$.

**Proof.** Between consecutive entries insert the complement of their union, making a path of $2l_v+1$ low rows with consecutive rows disjoint. Join all disjoint pairs of rows in the new graph. An independent set takes at most $l_v+1$ vertices on this path, with equality only by taking the entire original list at $v$. The vertices where equality occurs form an independent set of $G$ by the edge condition. Thus the new independence number is at most the value in (1).

A point whose absence set has $b>0$ indices in one interval occurs at $l_v+1-b$ entries of the list and at $b-1$ of the inserted complements. A point present throughout occurs at $l_v+1$ entries. Each point therefore attains the bound (1). The vertex count increases by twice the increase in the independence number.

In fact these local conditions characterize the path replacement with the specified column counts. Start with a path of $2l+1$ low rows disjoint on consecutive vertices. Write $E_i$ for its even rows starting at index zero. An odd row is contained in the complement of the union of its two neighbors. For a point missing from the $E_i$ on $b$ indices in $c$ runs, its total is at most $l+1-b+(b-c)=l+1-c$. Thus attaining $l+1$ for old members and $l$ for nonmembers forces precisely the absence intervals above, with every odd row the full complement of the adjacent union.

### The shortest improvement of an optimum

For $l_v=1$ take $A_v+P,A_v+Q$ with disjoint nonempty additional sets $P,Q$. Both must be low and $A_v+P+Q$ high. With neighbors unchanged it suffices that no neighbor meet both $P,Q$.

Consequently in any graph maximizing $a/d$ on this cut the following restriction holds at every vertex $v$. Let $T$ be inclusion-minimal among exterior sets making $A_v+T$ high within the band. On $T$ join two points when some neighbor of $v$ contains both. **This graph is connected.** Otherwise split $T$ into two nonempty unions of components. The shortest improvement would increase $a$ with $d$ fixed. This applies to the graph after any deletion of edges preserving $a$.

More generally suppose a graph on the full ground has $a=(k-1)d$, with every row except some undersized ones low for the target cut. It suffices to replace all undersized rows by paths of the theorem, with at least one nontrivial replacement. In particular at size $k-1$ take $P,Q$ to be singletons $p,q$ with $A_v+p+q$ high. The two end sets are automatically low. Different vertices may choose different pairs, subject to just the edge tests.

## Lifting several ranks

On an old ground $M$ take any balanced graph as above and two maximum independent sets $I,J$. Add two fresh disjoint sets $X,Y$ of equal size $b$. Adjoin all of $X$ to the rows indexed by $I$ and all of $Y$ to those indexed by $J$. This preserves the column condition and disjointness on edges, even if $I,J$ overlap.

Pick $D$ outside $I\cup J$, no member adjacent to $I\cap J$. For each $v\in D$ independently choose a geodesic of $b$ exchanges
$$
                         X=T_0,\ldots,T_b=Y.
$$
Require all $A_v+T_i$ low and all $A_v+(T_i\cup T_{i+1})$ high. Require the other decorated rows low. All visits must be in the target band. Then $a'=a+b|D|$, with the same defect.

Indeed each fresh point changes once on each path, and each point of $M$ outside $A_v$ is absent throughout. An unchanged neighbor contains at most one of $X,Y$, so one endpoint gives a disjoint pair. Between two replaced neighbors use opposite endpoints. This proves the assertion by (1).

For disjoint $I,J$ one may take the entire remainder $D$, of size $d$. This preserves the strict margin on going from rank $k-b$ to rank $k$ with the same number of spare points. The accepted sets and adjacent unions must satisfy the new cut. One need not have a prescribed cut on $M$ if the old rows are obtained directly.

For example on $n=2k+h$ points start with a complete graph on $h+2$ singletons, reserving two vertices as $I,J$. It suffices to choose two disjoint $(k-1)$-sets $X,Y$ outside them and all the other singletons. At each of the $h$ remaining singleton anchors $z$ seek a geodesic $X\to Y$ whose consecutive unions become high upon adjoining $z$. The decorated rows and the anchored geodesic rows have size $k$. The inserted complements of the unions have size $k+h-1$. The paths may use different pairings and orders. The resulting independence number is $1+(k-1)h$ at defect $h$. This gives a simultaneous sufficient condition in every rank and order. Existence of these choices is not assumed.

## A size obstruction for branch sets

For the [weighted inequality on edges](Weighted-Branches.md#a-direct-inequality-on-the-branches), put $h=n-2k$, let $Q$ be total vertex price and $R$ the maximum score attained by all point columns. Define
$$
   E=\sum_v q_v(|A_v|-k),\qquad
   L=\sum_{e=vw} b_e(|A_v\cap A_w|-s_e).
$$
Summing the point scores gives $\sum b_e|A_v\cap A_w|=kQ+E-nR$. At $r=k-1$ the exact margin for a contradiction is therefore
$$
         R+\sum b_e s_e-(k-1)(Q-2R)=Q-(h+1)R+E-L.               \tag{2}
$$
Moreover
$$
                            kQ+E\le 2nR.                          \tag{3}
$$
Indeed if $J$ is a maximizing point column, deleting any $v\in J$ is allowed and cannot help. Thus $q_v$ pays at least the penalties of its incident edges within $J$. Summing gives $q(J)\ge2 b(E[J])$ and so $q(J)\le2R$. Sum over points.

When all branch sizes equal $k$, a proof by this inequality requires
$$
                    h+1<Q/R\le4+2h/k.
$$
Thus $k(h-3)\ge2h$ rules out every such weighted branch certificate with all branches of size $k$. In particular the [four-set](Six-Exchange-Paths.md) and [wheel](Exchange-Wheels.md) choices of prices, with $Q/R\le4$, cannot work with only size-$k$ branches for **any** $h\ge3$. At $h=3$ with four equally priced branches and just one of size $k+1$, (2) requires every pair to attain its full deletion budget. A further inevitable loss on any edge, writing $e_v=|A_v|-k$, is
$$
              |A_v\cap A_w|-s_e\ge(e_v+e_w-h+1)_+ .
$$
There must be $s_e+1$ nonempty insertion groups, and only $|A_v\cap A_w|+h-e_v-e_w$ exterior points are available. These restrictions are reasons to allow larger low rows or to change the operation. In (1) the complements of unions supply additional rows of their own.
