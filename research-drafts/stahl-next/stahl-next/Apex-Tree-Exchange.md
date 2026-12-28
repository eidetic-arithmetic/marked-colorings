# Moving a maximum cut through simultaneous tree exchanges

**Jason Gray and Nick Etz**

Research, construction and checking assisted by OpenAI models.

[Tree and block theorem](Tree-Exchange.md#a-tree-at-a-vertex) · [Edge covering problem](Apex-Cuts.md#choosing-the-smallest-correction) · [Six-point source](Beyond-Intervals.md#an-obstruction-in-every-rank)

Take distinct nonempty proper sets $C_v$ with positive weights $q_v$. Use as ordinary edges any specified disjoint pairs. Assume every point column is independent of maximum weight $a$ and the defect $d=\sum q_v-2a$ is positive. Write
$$
      H(q)=\min_w\left(\sum_e w_e-a\right)
$$
under the following conditions on nonnegative weights on the ordinary edges.
$$
    \deg_w(v)\ge q_v,\qquad
    q(J)-2w(E[J])\le a\quad\text{for every vertex subset }J.        \tag{1}
$$
This is the [maximum-cut cost](Apex-Cuts.md#choosing-the-smallest-correction) before normalization. Every vertex has a neighbor, since some maximum column misses it. Large edge weights work. The total weight required on edges to the extra vertex is $2H(q)-d$ at the minimum.

On the full disjointness graph, zero-weight rows outside the specified support make no difference to $H$. Delete them and move each edge weight lost at a positive vertex to any surviving edge at that vertex. No required internal sum for a positive subset decreases. In the reverse direction the inequalities on subsets containing zero rows follow by deleting these rows.

## Tree transport

At each $v$ put a tree $T_v$ with $l_v$ edges. Place sets $A_{v,i}$ at its nodes, all containing $C_v$ and with each point outside $C_v$ absent on a nonempty connected subtree. Between adjacent nodes place a subdivision vertex with label the complement of the union. Use low node labels and high unions in the target cut. On every old edge choose a disjoint pair of nodes, one in each of the trees it joins. Give each node and subdivision vertex the old row weight $q_v$. Require the old points and the new trees to be on the same ground, allowing the old columns to be extended by any further maximum independent sets for new points before starting.

Let $q'$ be the resulting weights and $L=\sum_v l_v q_v$. Then
$$
                a'=a+L,\qquad d'=d,\qquad H(q')\le H(q).          \tag{2}
$$
Here use the chosen disjoint pairs and the subdivided tree edges, with any additional disjoint pairs allowed. Equality of the two $H$ values holds if every edge is either between a subdivision vertex and a node in its own tree, or between nodes projecting to an ordinary edge of the old graph.

**Proof.** A point absent on $b>0$ nodes belongs to $l_v+1-b$ nodes and $b-1$ subdivision vertices in that part. The other points occur at all nodes. Thus the column weights increase by $L$.

Move each old edge weight onto its chosen pair, splitting it among several choices if desired. Put $q_v/2$ on each edge of the subdivided tree. This adds exactly $L$ to the total. For each choice of vertices in this part, the local score in (1) is $q_v$ times the number of components of the selected forest. It is at most $l_v q_v$ unless the chosen vertices are precisely the original nodes, giving $(l_v+1)q_v$. Indeed one vertex per component gives an independent set. The only independent set of size $l_v+1$ consists of the nodes, since any $b>0$ selected subdivision vertices exclude at least $b+1$ nodes. Adding a subdivision vertex to all nodes merges two components. Consequently the parts earning the extra $q_v$ pay all the old penalties between them, giving the required upper bound $a+L$ by (1). This also proves maximality of the independent point columns.

All internal tree vertices have enough degree. For a leaf $i$ with neighbor $j$ before subdivision, take $x\in A_{v,j}\setminus A_{v,i}$. Such a point exists since the union is high and the two nodes are low. Connected absence makes the leaf the **only** node without $x$. The old point column $J_x$ omits $v$. Adding $v$ to it in (1) shows that the weight from $v$ into $J_x$ is at least $q_v/2$. Every node in each of those other parts contains $x$. All that weight must therefore land on the leaf, which also gets $q_v/2$ on the internal edge. Trivial trees retain their old degrees. This proves (2).

For the converse project all external weights onto the old edges. A test $J$ in (1) lifts by taking all nodes in its parts and all subdivision vertices in the other parts. It gains weight $L$ without changing its internal edge payment. Thus all the old score bounds hold. Write $Z_v$ for the weight internal to part $v$. Its subdivision vertices require $Z_v\ge l_v q_v$, and the nodes require projected degree at least $(l_v+1)q_v-Z_v$. Spend at most $Z_v-l_v q_v$ to restore the degree to $q_v$ if necessary, using any incident old edge. Increasing an edge weight preserves all score bounds. This constructs old weights of total at most the new total less $L$ and proves equality.

The proof permits keeping separate copies of a row. Whenever the full disjointness graph is used, combining identical rows preserves $H$. Aggregating gives the inequalities by taking whole groups. Conversely split incident weights at each end in proportion to its copy weights, independently at the two ends. Degree bounds follow immediately. For an arbitrary subset of copies the score is the expected old score when each row is selected independently with probability equal to its selected weight fraction.

## Preserving a correction at every rank

Take two disjoint maximum columns $I,J$ in a full disjointness graph. At each row outside them, in a collection $D$ of weight $d$, use the one-edge tree
$$
               C+x,\qquad M\setminus C,\qquad C+y
$$
on adding two points $x,y$ to the old ground $M$. Adjoin $x$ to the rows of $I$ and $y$ to those of $J$. Assume these rows can all be low in the new band.

Suppose the rows of $D$ are inclusion-minimal in the support and no two of them cover $M$. Each subdivision vertex can only be adjacent to the two nodes of its own tree. Indeed an adjacent node would have old label contained in $C$. Two subdivision vertices cannot be disjoint by the union condition. All other disjoint pairs project to old disjoint pairs. Thus
$$
           a'=a+d,\qquad H(q')=H(q).
$$
In the next lift use the columns of $x,y$. The rows left over are the bare complements $M\setminus C$, pairwise incomparable and missing both fresh points. All other rows use a fresh point. The two extra conditions are therefore preserved. So is the normalized margin $(a-rd)/H(q)$ on increasing $r$ by one.

## A sharp example

On six points number the following rows from one to nine.
$$
          03,\ 13,\ 04,\ 14,\ 24,\ 34,\ 035,\ 125,\ 025 .
$$
Give row 8 weight two and all others weight one. The common load is four and the defect is two. The minimum $W=\sum_e w_e$ in (1) is **six**, so $H=2$. Here is a covering and a matching lower bound.

Use weight one on edge $68$ and half on each of
$$
             14,\ 18,\ 23,\ 25,\ 29,\ 38,\ 47,\ 49,\ 57,\ 69 .
$$
The [integer check](apex_tree.py) tests all 512 subsets for (1). To see $W\ge6$, use the degree inequality at 8 and the score inequalities on
$$
 13456,\ 12367,\ 2458,\ 2478,\ 13679,\ 4589,\ 2789,\ 5789.
$$
Each displayed set has weight five, so requires internal edge weight at least a half. No edge is charged twice across the eight sets and the degree inequality. This gives $2+8/2=6$.

Use the columns of points 2 and 3. The remaining rows are $04,14$, satisfying the two conditions for the lift. As in [the construction beyond intervals](Beyond-Intervals.md#an-obstruction-in-every-rank), at $n=2k+2$ the lift preserves the admitted row sizes $k,k+1$ and the absence of complementary rows. At every $k\ge2$ it follows that
$$
                a=2k,\qquad d=2,\qquad H=2 .
$$
Thus there are **optimal** balanced measures requiring total extra-vertex weight two before normalization, even if any other rows of the same cut are allowed with zero row mass. At the last residue their best normalized improvement over the triangle in [the maximum-cut problem](Apex-Cuts.md#the-dichotomy) is exactly one. This is a statement about the specified measures. Other measures on the same cut may have smaller corrections or larger improvements.
