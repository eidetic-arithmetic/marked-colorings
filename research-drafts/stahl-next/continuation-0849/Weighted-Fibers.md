# Median compression through five arbitrarily marked points

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the weighted median count and the four-point test. Sol independently found the four-point test and supplied the constraint on its conflicting neighbors.

At width two, take rank $k\ge4$, demand $u+e(S)$ with $u\ge1$ and palette size $2u+1+e(N)$ as in [the palette tree](Palette-Tree.md). Take **any** five points $E$, of total mark $v=e(E)$, and put $J=N\setminus E$. Reduce to rank $k-2$ on $J$ with one dummy point. The same palette gives proper lists of size at least
$$
                 u+e(X)+\mathbf1_{\text{dummy present}}\lfloor v/5\rfloor
$$
for each new site with trace $X$ in $J$. The marks on all retained points stay unchanged. There are still $v-\lfloor v/5\rfloor$ excess names in the budget for a genuine reduced saving, so this does not prove rank descent in the presence of positive exterior marks.

## A common distribution for the two layers

Use the binary median rule from [the coupling of fibers](Palette-Tree.md#coupling-the-fibers). Use a common random cyclic order of $E$ and intervals with uniformly random initial position. Take the law of orders sufficiently close to uniform that every collection of four pairs has mass strictly below half under the induced pair law $\mu$, and likewise for triples. Choose the law generically so that no collection on either layer has mass exactly half. This is possible because every pure cyclic order gives masses in multiples of $1/5$, so the finitely many equations to avoid are proper affine equations. The point marginals remain exactly $2/5$ on pairs and $3/5$ on triples. Consecutive intervals in the same order couple the laws on disjoint placements as needed. Thus all lists of binary median bits are proper simultaneously. Trim the original lists to the exact demands.

For either layer, regard a label as a set of edges of the complete graph on the five points, recording the pairs where it occurs or, on the triple layer, the complementary pairs. The Johnson graph is the line graph in these coordinates. For a median-negative label, each connected component of its active graph has mass less than half. Indeed its image is a positive vertex different from the median in the binary component tree. If there is more than one nonempty edge component, the total number of edges is at most $\binom32+\binom22=4$. If there is a single component, its size is at most five by the choice of the law. Therefore **every median-negative label has at most five active sites, and their combined mass is strictly below half**.

## Traces without the dummy

Here $|X|=k-2$. Put $d=u+e(X)$ and for each name let $a$ be the number of pairs carrying it. Let $b$ be the number of four-sets of $E$ containing at least one such pair. For every four-set $F$, a common disjoint site consists of $J\setminus X$ and $E\setminus F$. Hence the labels over pairs of $F$ have union size at most $d+1+e(F)$. Summing gives
$$
                       \sum a=10d+4v,\qquad \sum b\le5d+5+4v .
$$
For a median-negative name $a\le b$. In fact one edge lies in three four-sets, at least two edges with a common point lie collectively in four, and edges with no common point lie collectively in all five. For a positive name $a\le b+5$, with equality only when the name is universal over all ten pairs. Thus the positive count $m$ is at least $d-1$.

Suppose $m=d-1$. All inequalities are equalities. The positives are universal. Every active negative is either a full star on the five points or has exactly five edges with no common point. Let $s_i$ count the full stars at $i$ and put $t_i=e_i-s_i$. Write $B$ for the number of active negatives of the second kind. Every four-set $F$ sees each of these $B$ names, and the union bound at $F$ is exact. Thus
$$
                        B=2+t(F)
$$
for every four-set. The five $t_i$ are therefore equal to some integer $t$, and $B=2+4t>0$. The exact pair sizes imply each pair has $1+2t=B/2$ of those $B$ names. Averaging under $\mu$ contradicts the strict upper bound of half on every negative mass. This proves $m\ge d$.

## Traces with the dummy

Here $|X|=k-3$, and the full $J\setminus X$ is an opposite site. The total union size $L$ over all triples is at most $d+1+v$. The mean list size is $d+3v/5$ by the point marginals. If any active name is median-negative, its active mass is strictly below half, so
$$
                  d+3v/5<m+(L-m)/2,
                  \qquad m>d-1+v/5 .
$$
If all active names are median-positive, the stronger bound $m\ge d+3v/5$ holds immediately. In either case $m\ge d+\lfloor v/5\rfloor$.

The proof uses the weighted upper shadows of the label supports and a distribution whose marginals exactly see those weights. It does not require the local triangle union bound from the common tree lemma.

## Four unmarked points give a two-choice reduction

Take width two, rank $k\ge4$, and four unmarked points $E$. Take $J=N\setminus E$ and use all $(k-2)$-sets $X$ of $J$ as the new sites. Use the notation of the palette-tree theorem and exact old lists. For each $X$ let $d_X=u+e(X)$. The six lists on $X\cup U$, $U\in\binom E2$, have size $d_X$. Their union $L_X$ has size at most $d_X+1$, since $J\setminus X$ is one disjoint site.

Choose a probability distribution on pairs invariant under complementation, with the masses of the three antipodal pairs generic. Thus a set of pairs has mass exactly half precisely if it picks one from each antipodal pair. Assign to $X$ all names of mass strictly greater than half. If $X,Y$ are disjoint, then for any one name the two masses sum to at most one, by coupling complementary exterior pairs. Therefore these lists are proper, and any name of mass exactly half at $X$ is also safe against all already assigned names of neighbors.

At any trace, total missing mass among names of the union is at most one. Hence a shortfall occurs only when the union has size $d_X+1$, there are exactly $d_X-1$ fixed names present everywhere, and two more names split the six exterior pairs into complementary classes of mass half. Each such class picks one pair from each antipodal pair. It is thus three pairwise intersecting edges of a four-point complete graph, a star or a triangle. Exactly one choice varies by presence of a unique point $p_X\in E$, and the other by omission of that same point. Write the respective names as $c_X^+,c_X^-$.

For disjoint short traces $X,Y$ a shared name is possible only if its two supports on exterior pairs are identical. Indeed both supports have mass half and the one at $Y$ avoids the exterior complements of all pairs in the support at $X$. For a selector of one pair from each antipodal pair this forces equality. Thus $p_X=p_Y$ and a shared name has the same sign.

Consequently it suffices to solve four independent Boolean problems, one per point. For each short trace choose a sign. For disjoint short traces with a coincident plus name forbid choosing both plus signs. With a coincident minus name forbid choosing both minus signs. Any solution gives a genuine smaller coloring with the same palette, demand rule and marks, after trimming. If these constraints fail, they witness only failure of this particular reduction. The traces with one or three exterior points have not been used.

### Opposite conflicts require disjoint hole pairs

There is a further restriction from uncompressed sites. Suppose at a tied trace $X$, one short neighbor $Y$ conflicts in its first varying color and another neighbor $Z$ in its second varying color. The two associated core hole pairs $J\setminus(X\cup Y)$ and $J\setminus(X\cup Z)$ are disjoint. Otherwise choose $i$ in both holes and an exterior point $t$ distinct from the shared point $p=p_X$. The actual site $X+i+t$ must contain all but at most one label of $L_X$: choose two different exterior pairs for $X$, one with and one without $p$, whose union with $t$ has size at most three. A common disjoint site traversing the complementary core to $X+i$ then bounds the union of their actual palettes with that of $X+i+t$ by $d_X+e_i+1$. But each tied color is forbidden at $X+i+t$ by a suitable actual lift of its respective neighbor $Y$ or $Z$: among the pairs avoiding $t$, both phases at $p$ occur. This contradiction proves the hole disjointness. In particular no two disjoint traces can have both tied colors in common. It does not yet exclude a contradictory longer implication cycle.
