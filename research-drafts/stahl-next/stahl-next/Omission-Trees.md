# Counting the same omitted names across exchange directions

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Sol developed the
omission comparisons and tree charges. This version keeps the signed
caps and identifies the nonnegative remainders.

[Initial price question](Stahl-Unrestricted-Appendix.md#1-the-first-experiment-i-would-run)
· [Exchange flags](Exchange-Flags.md#the-two-sampling-laws)
· [Comparison prices](Band-Comparisons.md#price-and-losses)
· [Central splits](Central-Cliques.md#transfer-and-contradiction)

## The readings and the two split losses

Use $n=2k+h$, $h\ge2$, $k\ge2$, a palette $\mathcal P$ of $W+h+1$
names and exact site lists of size $e(S)+1$. Use increasing
complementary readings on the band agreeing with these sites.
These exist by prescribing opposite values on complements of sites,
then extending the consistent intersecting family of positive
readings. Indeed no two prescribed positive sets are disjoint, and
each prescribed negative set has a prescribed positive complement.

At every $(k+1)$-set $X$ let $Y=\bar X$ and write
$$
 \tau_X=e(X)+1-|P_X|,\qquad |P_Y|=e(Y)+h+\tau_X .
$$
Thus $\tau_X\ge0$ at a high. Use signed $\tau$ at every such set,
including lows. Put
$$
 M_i=P_X\setminus P_{X-i}\quad(i\in X),\qquad
 C_X=\bigcap_{i\in X}P_{X-i}.
$$
For $U\in\binom Yh$ set $L=e(U)+h-1$, $S_i=Y-U+i$ and
$$
 \begin{aligned}
 Q_i(U)&=\mathcal P\setminus(P_{X-i}\cup P_{S_i}),\\
 B_i&=P_X\cap P_{S_i},\qquad D_i=P_Y\cap Q_i,\qquad
 q_i=|P_X\cap Q_i|.
 \end{aligned}
$$
The disjoint sites cover $N\setminus U$. Hence $|Q_i|=L$,
$B_i\subseteq M_i$, $q_i=e_i-\tau_X-|B_i|$ and $|D_i|=L-q_i$.

For $T_{ij}=Y-U+i+j$ let $Q^0_{ij}=\mathcal P\setminus(P_X\cup P_{T_{ij}})$.
The split of $X,T_{ij}$ into $X-i,S_i$ loses precisely
$Q_i\setminus Q^0_{ij}$. These are the names present at some end
and absent from both pieces. The reverse split loses
$Q_j\setminus Q^0_{ij}$. The difference of the loss indicators is
$\mathbf1_{Q_i}-\mathbf1_{Q_j}$. Restricting the first split to
$P_X$ costs $q_i$, **independently of the second direction** $j$.

## One set of omissions across all directions

Fix $U$ and take any tree $F$ on a nonempty set $I\subseteq X$.
Let
$$
 \rho_I=\sum_{c\in P_X}(|\{i\in I:c\in M_i\}|-1)_+ .
$$
Then
$$
 \left|P_Y\cap\bigcap_{i\in I}Q_i\right|
 \ge L-\sum_{i\in I}q_i-(|I|-1)\tau_X
               +\sum_{ij\in F}\tau_{T_{ij}}-\rho_I .             \tag{1}
$$
In particular with $I=X$ one has $\rho_X=|C_X|-1-k\tau_X$
by subtracting $|\bigcup_i M_i|$ from $\sum_i |M_i|$. Therefore
$$
 \left|P_Y\cap\bigcap_{i\in X}Q_i\right|
 \ge e(U)+h-|C_X|-\sum_i q_i+\sum_{ij\in F}\tau_{T_{ij}} .        \tag{2}
$$
If $|C_X|=1$, all $q_i=0$ and the graph of high $T_{ij}$ is
connected, **all the $Q_i$ are identical**. In fact on every high
edge $\tau_{T_{ij}}=0$ by using a spanning tree containing it.

### Proof with the excesses retained

Put $\gamma_{ij}=|B_i\cap B_j|$ and
$r_{ij}=|P_{T_{ij}}\setminus(P_{S_i}\cup P_{S_j})|$.
The union of the two site lists has size
$|P_Y|-|D_i\cap D_j|+|B_i|+|B_j|-\gamma_{ij}$, giving
$$
 |D_i\cap D_j|
 = L-\tau_X+\tau_{T_{ij}}-q_i-q_j-\gamma_{ij}+r_{ij}.
$$
For each $c\in P_Y$ put $Z_c=\{i\in I:c\notin D_i\}$, and let
$\kappa_F(Z)$ count components induced on $Z$, zero for the empty
set. The exact difference between the left side of (1) and its
right side is
$$
 \sum_{ij\in F}r_{ij}
 +\left(\rho_I-\sum_{ij\in F}\gamma_{ij}\right)
 +\sum_{c\in P_Y}(\kappa_F(Z_c)-1)_+.                             \tag{3}
$$
Indeed in $\sum_{ij\in F}|D_i\cap D_j|
-\sum_{i\in I}(\deg_F(i)-1)|D_i|$ a name contributes
$1-\kappa_F(Z_c)$ by the tree count. In the middle term of (3)
each name contributes to the $\gamma$ sum on at most a forest on
its missed directions. This also proves the same repeated-name
bound for comparisons using different $U$ on different edges,
provided their direction pairs together form a forest.

When (1) is sharp, each $Z_c$ is empty or connected,
every compared upper list is exhausted by the two facets, and
for each name missing in at least two directions in $I$ the edges
counted by $\gamma$ must connect **all** its missed directions in
$I$. At fixed $U$ any maximum-weight spanning tree with weights
$\tau_{T_{ij}}$ is available in (1).

## A common block when the holes vary

Fix $V\in\binom Y{h-1}$ and use all $U=V+v$ with $v\in Y\setminus V$.
Write
$$
  T_i^V=Y-V+i,\qquad
  D^V=P_Y\setminus P_{Y-V},\qquad
  D_i^V=P_Y\setminus P_{T_i^V}.
$$
Every member of $D_i^V$ is in **every** $Q_i(V+v)$ by inclusion
and complementation. Also $D_i^V\subseteq D^V$ and
$|D^V|=e(V)+h-1+\tau_X$. More precisely for each such $U$,
$$
 |D_i^V|= e(V)+h-1+\tau_{T_i^V}-q_i(U)+
           \big|P_X\cap(P_{T_i^V}\setminus P_{S_i})\big| .       \tag{4}
$$
This follows by subtracting the $P_Y$ portion of $P_{T_i^V}$
from $P_Y$ and using the formula for $|B_i|$. Bound the union
of losses from $D^V$ over any nonempty $I\subseteq X$. This gives
$$
 \left|\bigcap_{i\in I}\bigcap_{v\in Y\setminus V}Q_i(V+v)\right|
 \ge e(V)+h-1-(|I|-1)\tau_X+
       \sum_{i\in I}\left(\tau_{T_i^V}-\min_v q_i(V+v)\right).
                                                                    \tag{5}
$$
The minima can come from different hole sets. The surviving names
are common to **all** of them.

## A tree of hole sets cancels the marked price

Take a tree $G$ on $r$ different $(h-1)$-sets $V$ of $Y$. Suppose
they cover $Y$, adjacent nodes differ in one point and the nodes
containing each point form a connected subtree. Consecutive windows
of length $h-1$ in a linear order of $Y$ always work. Use any
direction $i=i(VV')\in X$ on each edge, with $U=V\cup V'$, and put
$$
 w(VV',i)=\tau_{T_i^V}+\tau_{T_i^{V'}}-q_i(U).
$$
Then
$$
 1+\sum_{VV'\in G}w(VV',i)
 \ \le\ \left|\bigcap_{V\in G}P_{Y-V}\right|+(r-1)\tau_X .          \tag{6}
$$
In particular one may maximize separately over the direction of
every edge. There is no injectivity condition on those directions.

Indeed $D_i^V,D_i^{V'}$ are both subsets of $D_i(U)$ of size
$e(U)+h-1-q_i(U)$. By (4),
$$
 |D^V\cap D^{V'}|
     \ge e(V\cap V')+h-1+w(VV',i).
$$
Summed over edges, the left side is bounded above by
$\sum_V|D^V|-|\bigcup_VD^V|$ by counting each name in the forest
on the nodes where it is missing. The subtree property gives
$$
       \sum_V e(V)-\sum_{VV'\in G} e(V\cap V')=e(Y).
$$
Use $|P_Y|=e(Y)+h+\tau_X$ and
$\bigcup_V D^V=P_Y\setminus\bigcap_VP_{Y-V}$ to obtain (6).

The difference in (6) is again exact. Include the number of excess
components beyond the first for each nonempty set of nodes
$\{V:c\in D^V\}$. On each edge add both final nonnegative terms
in (4), one at each end, and the two counts
$$
 \big|D_i(U)\setminus(D_i^V\cup D_i^{V'})\big|,\qquad
 \big|(D^V\cap D^{V'})\setminus(D_i^V\cap D_i^{V'})\big|.
$$
These are precisely the losses in the two inclusions and the
forest count. In particular the first displayed term is an agreement
loss restricted to $P_Y$, since $T_i^V\cap T_i^{V'}=S_i$.

### The exchange matrix at width two

Here $V$ ranges over the single points $p\in Y$ and **every** tree
on $Y$ qualifies. If $\tau_X=0$ and $C_Y$ is empty, the graph with
edge $pv$ whenever $\max_i w(pv,i)\ge0$ must be disconnected.
Thus there is a nontrivial cut of the columns such that for every
pair $p,v$ across it and every $i\in X$,
$$
        q_i(\{p,v\})\ge1+\tau_{Y-p+i}+\tau_{Y-v+i}.                \tag{7}
$$
In the [exchange matrix](Exchange-Flags.md#the-two-sampling-laws)
at this high $X$, a one at $(i,p)$ says that $Y-p+i$ is high.
In particular **any row spanning the cut with two ones has to
pay at least one actual name on that pair of columns**. Since
$q_i\le e_i$ here, the support of every unmarked row lies entirely
on one side of the same cut. Equivalently, connectivity of the
cliques on the supports of the unmarked rows forces a common
name on $Y$ too.

At equality in (6), the sets of missing facets of every name on
$Y$ must be connected in **every** maximizing tree attaining
equality. For example if $\tau_X=0$, $|C_Y|=1$ and every edge has
maximum weight zero, each such set is empty, a singleton or the
entire ground $Y$. Any other set of size at least two would be
disconnected in the star centered outside it. This conclusion
concerns actual names simultaneously across all trees.

The cost in (7) can recur for many pairs. The forest argument
controls this repetition inside a tree. It does not supply an
additive global price for overlapping trees, nor identify a common
name on $Y$ with one on $X$, whose palettes are disjoint.

### Rigidity when all column pairs attain zero

Under the last example's hypotheses the entire facet table of $Y$
is determined up to a permutation of names. There is one common
name, one name in $P_Y$ on **none** of its facets, and $e_p$
names omitted exactly at $Y-p$ for each $p\in Y$. Indeed with
$m=k+1$ the sum of the sizes of the $D^{\{p\}}$ is $e(Y)+m$.
Their union has size $|P_Y|-1=e(Y)+1$. The difference $m-1$ can
only be paid by exactly one name missing on all $m$ facets. Now
$|D^{\{p\}}|=e_p+1$ gives the rest. In particular, on these facets
all names except the common one that occur at all read as actual
point stars. The argument needs the joint table for the same
extension over every comparison.
