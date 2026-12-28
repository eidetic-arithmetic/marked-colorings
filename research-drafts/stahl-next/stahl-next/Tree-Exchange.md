# Simultaneous tree replacements and a converse for critical graphs

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Price test](Balanced-Row-Graphs.md#the-price-test) · [Paths at vertices](Vertex-Exchange.md#the-simultaneous-replacement-theorem) · [One omitted point](Paired-Crossings.md#only-one-side-of-the-cut-is-needed)

Use a complementary cut on the band $k\le |A|\le n-k$ of $N$ with $n=2k+h$, $h>0$, low on the $k$-sets. A balanced graph has low labels, disjoint on edges, and every point in exactly $a=\alpha(G)$ labels. Its defect is $d=|V|-2a$. The strict price test is $a>rd$, with $r=k-1$ sufficient to settle all residues. We give a construction and a converse for this test.

## A tree at a vertex

Replace a vertex of label $C$ by a tree $T$ with $l$ edges, subdividing each edge once. At the original nodes $v$ of the tree put low sets $A_v$. Require the following.

* Every point of $C$ belongs to every $A_v$. Each other point is absent on a **nonempty connected subtree** of nodes.
* For each tree edge $vw$ the union $A_v\cup A_w$ is high in the band. Use its complement at the subdivision vertex.

One can replace any number of vertices at once. The starting graph must have disjoint sets on edges and all point columns maximum. The sets being replaced need not be low and can even be empty. For each old edge require one disjoint pair across the two lists of original nodes and join that pair. An unchanged vertex uses just its old label, which must be low. Then
$$
               a'=a+\sum l,\qquad d'=d.                          \tag{1}
$$

Indeed in the subdivided tree only the set of all original nodes attains $l+1$. Selecting a nonempty set of $b$ subdivision vertices rules out at least $b+1$ nodes, by acyclicity. Thus the replacements where $l+1$ is attained form an independent set of the old graph. For a point absent from $b$ nodes on $c$ connected components there are exactly $b-c$ tree edges inside its absence set. Its total on the replacement is $l+1-c$, with $c=0$ for no absence. The columns therefore meet the upper bound and counting vertices proves (1).

Several restrictions on this construction are exact.

1. If one just assumes disjointness on the subdivided tree, then $l+1-c$ is an upper bound. Equality for the prescribed totals $l+[y\in C]$ at **every** point $y$ forces the subtree condition, as well as the full complements of the unions.
2. At each node $v$,
   $$
                    |A_v|\ge |C|+l .                             \tag{2}
   $$
   Root at $v$. On every edge from parent to child pick a point of the parent absent from the child. The union is high and both rows are low, so such a point exists. Its connected absence subtree has the child as its unique node nearest the root. Thus the choices are distinct and all lie in $A_v\setminus C$. In particular $l\le k+h-1-|C|$.
3. If $l>0$, no three nodes have pairwise disjoint sets $A_v\setminus C$. At the median of three such nodes every point outside $C$ is absent, since it is absent at two of the three nodes. This contradicts (2).

### The choice of a tree costs nothing

Suppose instead we are given a bipartite graph with parts of sizes $l+1,l$, the larger part its unique maximum independent set. It contains a spanning subdivided tree with the larger part as original nodes. Indeed for the $l$ neighborhoods on that side, any $b>0$ cover at least $b+1$ nodes, or replacing the covered nodes violates uniqueness or maximality.

Here is the general selection argument. Given a collection of sets in which any $b>0$ members cover at least $b+1$ elements, select a pair in each set so the pairs form a forest. Use induction on the number of sets. A proper nonempty subcollection with equality gives a tree on its union by induction. Contract that union to a single element. For any remaining subcollection whose union meets the contracted set, apply the old inequality to it together with the contracted subcollection. This gives the required inequality after contraction. Unions avoiding it retain their old sizes. Expand the contracted element on the selected pairs by any legal choices. If no proper nonempty subcollection has equality, choose any pair in one set, contract it and discard that set. Each remaining union loses at most one element and has the required size. The one-set case is immediate. Expansion in either construction preserves acyclicity.

In the bipartite graph the forest is a tree by counting. With the specified column totals, restriction 1 applies on it. Extra internal edges at the subdivision vertices can be discarded.

## Decomposition at any omitted point

Let $G$ be a balanced graph. Fix any point $x$. Write $O$ for the $a$ vertices containing $x$ and $E$ for the other $a+d$ vertices. Regard each $o\in O$ as a hyperedge $L_o$ of its neighbors in $E$. Then
$$
              H_o:=N\setminus A_o=\bigcup_{v\in L_o} A_v.        \tag{3}
$$
Indeed if a point missing at $o$ occurred at no neighbor we could add $o$ to that maximum column. Write $L(J)$ for the members of $O$ meeting $J\subseteq E$. The independence bound is equivalent to
$$
   |L(J)|\ge |J| \quad\text{for each independent }J\subseteq E. \tag{4}
$$
One can take exactly the vertices of $O\setminus L(J)$ along with $J$. Equality holds on the trace of every point column by (3). Also every nonempty set of $b$ hyperedges covers at least $b+1$ vertices by [strict expansion](Balanced-Row-Graphs.md#removing-all-inessential-edges).

Call a nonempty $B\subseteq E$ tight if exactly $|B|-1$ hyperedges are wholly inside it, and denote those hyperedges by $O_B$. Tight sets include all singletons. Intersecting tight sets have tight union and tight intersection. Indeed the number of internal hyperedges is supermodular and bounded by $|B|-1$ on nonempty sets. The maximal tight sets therefore partition $E$.

**Block theorem.** On **each** tight $B$, put $l=|B|-1$ and $C_B=\bigcap_{v\in B}A_v$. The rows of $B$ and $O_B$ give precisely a tree replacement of $C_B$ as above, allowing extra edges. This works simultaneously on all maximal blocks.

Select a pair of neighbors for each $o\in O_B$ by the forest argument. This gives a tree on $B$. For a point $y$ consider the part of its column outside $B\cup O_B$. It has at most $a-l$ vertices since every vertex of $O_B$ could be appended to that part. Thus the count on $B\cup O_B$ is at least $l$. For $y\in C_B$ it is $l+1$. Otherwise the bound $l+1-c$ with $c\ge1$ forces $c=1$ and equality. This proves the assertion, including the high unions.

If two labels in $B$ are disjoint, their connecting path is the entire tree. Indeed $C_B=\varnothing$. Every point of a node on the path is absent from at least one endpoint, so its connected absence set cannot meet a branch off that node. Thus a neighbor on such a branch would contain the entire junction label. Their union cannot be high. Joining the endpoints by disjointness gives an odd cycle with all point counts $l$.

## The reduced graph

Assume $G$ is connected and $\alpha$-critical of defect $d>1$. This is the case left by the [general reduction](Balanced-Row-Graphs.md#removing-all-inessential-edges) if one does not obtain a circular partition.

* No block has an internal edge between two of its original nodes. If there were one, its endpoints would give the spanning cycle just proved. The remaining graph has independence number at most $a-l$ by adjoining $O_B$. The cycle bound is $l$, so every edge between this block and the rest would be dispensable. Connectedness would leave only the cycle, of defect one.
* Contract each maximal block together with its $O_B$ to a vertex labeled $C_B$, retaining the set
  $O_0=O\setminus\bigcup_B O_B$
  unchanged. Put an edge for each adjacency between the parts, ignoring multiplicity. Call the resulting graph $G_0$. Its independence number is $a_0=|O_0|=a-\sum_B l_B$ and each point column is maximum. Indeed an independent set lifts by taking the original nodes in each selected block and $O_B$ in each unselected block. This adds $\sum_B l_B$ to its size. The column counts follow from the block theorem. All edges have disjoint labels. The defect stays $d$.
* Conversely (1) applied to $G_0$ reconstructs the bound $a$, using one pair per projected edge and just the selected tree edges at the internal subdivision vertices. Criticality of $G$ forces **exactly** these edges. Thus each internal subdivision vertex has degree two, and each projected edge has a unique representative. The graph $G_0$ is itself $\alpha$-critical, since any dispensable edge could also be dispensed with after replacement.
* Every nonempty set of $b$ vertices of $O_0$ meets at least $b+2$ blocks. If it meets $s$ blocks, combine their internal hyperedges with the $b$ vertices and apply strict expansion. This gives $s\ge b+1$. Equality would make the union tight, contrary to maximality. In particular every $o\in O_0$ has degree at least three. The blocks can therefore be read off from just the degree-two vertices of $O$.

Here is the resulting simultaneous search rule. For every cut and every choice of $x$, existence of a strict graph certificate is equivalent to a strict circular partition or to the following data.

1. Choose a graph on an independent side $O_0$ of size $a_0$ and $a_0+d$ other vertices called blocks, $d>1$. Enforce the last expansion bound above and (4) on this graph. One may require connectedness and criticality.
2. Choose the cores $C_B\subseteq N\setminus\{x\}$ disjoint on block edges. At $o\in O_0$ the union $H_o$ of its adjacent cores must be high in the band. For every point $y$ require equality in (4) for $\{B:y\in C_B\}$. Label $o$ by $N\setminus H_o$.
3. Choose a tree replacement avoiding $x$ at the original nodes of each block. For each incidence $Bo$ some node in $B$ must have label contained in $H_o$. For each block edge there must be a disjoint pair of node labels. Require
   $$
                         a_0+\sum_B l_B>rd .
   $$

In step 2, formula (3) applies to the reduced graph because its columns are maximum, even if some cores are empty. Conversely the equalities and (4) give precisely the required column counts and independence number. Step 3 is then sufficient by (1). Each incident $o$ gives the bound $l_B\le |H_o|-1-|C_B|$ by (2), since the contained low label cannot equal $H_o$. Each leaf of a nontrivial tree needs an external incidence if the expanded graph is connected and critical. Indeed a leaf without one is a degree-one vertex, excluded by strict expansion on a singleton.

### The size budget on the reduced graph

The point equalities give $\sum_B|C_B|=\sum_{o\in O_0}|H_o|$. Consequently the exact margin at the last residue is
$$
  a-(k-1)d
    =d-\sum_{o\in O_0}(|H_o|-k-1)
       -\sum_B(k-|C_B|-l_B).                                    \tag{5}
$$
The first sum is nonnegative. At $h=2$ a block with $|C_B|+l_B=k+1$ has all its original rows of size $k+1$, and every incident $H_o$ has size $k+2$. All other blocks cost at least zero in the last sum. In every band, choosing high $(k+1)$-sets at all the $o$ and achieving $l_B\ge k-|C_B|$ at every block would suffice.

### At minimum defect

Choose a strict certificate of minimum defect and reduce it to a connected critical graph. Suppose $d>1$. For **every** omitted point and maximal block the labels on its original nodes must be pairwise intersecting. Otherwise the spanning cycle from that block, using a new disjointness edge if necessary, contributes $(l,1)$ to $(a,d)$. The remaining graph contributes $(a-l,d-1)$, since its independence number is at most $a-l$ and every point occurs that many times there. One of the two certificates would be strict at lower defect.

Even if all the labels intersect pairwise, an empty core leaves a balanced graph on deleting the block, by the same column count. Thus at $r=k-1$ an empty core can occur only with
$$
             k\le a-(k-1)(d-1)\le l\le k+h-1 .
$$
This gives a restriction on where a failure of reduction to smaller defect can occur. The remaining issue is to choose cores satisfying the joint equalities and enough replacements at once for an arbitrary cut.
