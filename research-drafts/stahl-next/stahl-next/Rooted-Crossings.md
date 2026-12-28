# Paired cuts from one starting set

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Linear alternative](Weighted-Cuts.md#the-linear-alternative) · [Paired crossings](Paired-Crossings.md#only-one-side-of-the-cut-is-needed) · [Directed paths](Cut-Paths.md#an-integer-inequality-on-every-path)

We consider an arbitrary complementary cut in the band $k\le |A|\le n-k$ of $N$, where $n=2k+h$, $h>0$ and all $k$-sets are low. The distinction between a proof from a single starting set and a single path already appears with three spare points. We first give an exact cut formulation and then classify a class of systems built from paths to common terminals.

## The paired deletion test

Fix a low starting set $X$ in the band. Use any list of weighted moves
$$
              H\longrightarrow L,\qquad
              L\subsetneq H,\quad H\text{ high},\quad L\text{ low},
              \qquad D=H\setminus L\subseteq X .
$$
Read the move and $\bar L\to\bar H$ as a pair. Both delete the same nonempty group $D$. Charge their weight $w_e>0$ **once** for removing both. Also include all upward edges of the Boolean lattice for free traversal and forbid removing them. Parallel moves may be combined. Require
$$
                      \sum_{e:\,i\in D_e}w_e=1\qquad (i\in X).           \tag{1}
$$

**Theorem.** The least weight of pairs whose removal blocks all directed paths $X\to\bar X$ is
$$
            \nu=\min_{f:\,f(X)=1}\sum_e w_e\big(f(H_e)-f(L_e)\big),     \tag{2}
$$
where $f$ runs over increasing self-dual bit functions. In particular $\nu\le1$. At equality we have a balanced measure of defect one and load
$$
                  Q=\sum_e w_e=|X|-\sum_e w_e(|D_e|-1).
$$
Thus $Q>r$ rules out saving in residue $r$. For $X$ of size $k$ and singleton deletions this gives $Q=k$.

Indeed an $f$ with $f(X)=1$ blocks the paths by removing its paid pairs. Conversely remove a blocking set and take the collection $\mathcal A$ reachable from $X$. It is upward closed and disjoint from $\bar{\mathcal A}=\{\bar S:S\in\mathcal A\}$, since paths reverse under complementation. Assign one on $\mathcal A$ and zero on $\bar{\mathcal A}$. On all remaining vertices use membership of any one point outside $X$. The assignment is self-dual, and respects every surviving arc. No arc leaves $\mathcal A$ or enters $\bar{\mathcal A}$ from outside, and on the remaining vertices no deletion moves the specified point. This proves (2).

Each point of $X$ gives cost one and each other point cost zero with $f(X)=0$. Hence $\nu=1$ is precisely
$$
                  f(X)\le\sum_e w_e(f(H_e)-f(L_e))
$$
for every increasing self-dual bit. Give weight one to $X$ and $w_e$ to each of $L_e,\bar H_e$. The last inequality bounds the weight of each intersecting selection by $Q$ after maximal extension. Every point attains $Q$ by (1). Total weight is $2Q+1$. This also proves necessity of (2) at one for that row construction.

## When a path decomposition is possible

Put capacity $w_e$ **on each arc** of the pair in the ordinary directed network. Upward arcs have infinite capacity. Half its minimum cut value is exactly the maximum mass $\lambda$ of a fractional packing of paths $X\to\bar X$ sharing capacity $w_e$ across both arcs of every pair. Charge multiplicity if a path uses both. A packing can be doubled by taking the complementary reversals, and a flow can be divided by two after path decomposition. Use ordinary max-flow min-cut. Equivalently a minimum ordinary cut gives a half-integral fractional cover by assigning each pair half its number of arcs leaving the cut.

We have
$$
                         \nu/2\le \lambda\le \nu\le1 .                  \tag{3}
$$
For the first inequality take every pair met by an ordinary cut. For the second a packing charges every path at least once to the pairs of a blocking set. For $|X|=k$ the mates can never occur together on a path. Indeed $H$ and $\bar L$ each contain an exterior point since both are high. The two opposite exterior traces of the deletion pair are nonempty, complementary and incomparable. Exterior points can only be added. Thus in this case the fractional cover uses ordinary zero-one incidence on paths.

**Equality $\lambda=1$ holds exactly when the capacities are a probability mixture of paths toggling each point once.** Every path drops every point of $X$ at least once. At unit total mass, (1) forces equality for each point on each positive path, with all capacities saturated since every group is nonempty. No deleted point is ever reinserted. All other points are inserted once. The converse follows by sending the mixture. This statement includes group deletions. At $|X|=k$ with singleton deletions they are the directed paths of the full marked test.

The ordinary cut and paired cut should be distinguished also from the [Goldberg–Karzanov theorem on integer symmetric flows, Theorem 3.5](https://alexander-karzanov.net/Publications/04_SF2003.pdf#page=12). Its dual is an odd barrier with directed capacity and a parity correction. In (2) the integral objects being selected are the pairs to delete. Even when no path can use both mates, the fractional packing and the minimum in (2) can differ strictly.

## Many exchange paths from the same root

Now $|X|=k$. Choose terminal $k$-sets $B_v\ne X$ with positive weights $b_v$, each reached from $X$ by successive exchanges of an original point for an exterior point through a high union. The exchanges on each path never reuse a point. Let $G$ have these indices as vertices, joining disjoint terminals, and put
$$
        B=\sum_v b_v,\qquad a=\max\{b(I): I\text{ independent in }G\}.
$$
Require the terminal star of **every point of $X$** to have weight $a$. We may restrict to $B>a$ since otherwise each terminal would contain $X$. Give every deletion on the path to $v$ weight $b_v/(B-a)$, adding all occurrences on the same arc pair. Call this a fan of exchange paths.

This gives $\nu=1$ and $Q=k$. In fact each $i\in X$ is deleted on the paths of total terminal weight $B-a$. When $f(X)=1$, the terminals still reading one have weight at most $a$, and all other paths pay at least once. This proves (1) and (2).

**A fractional matching lemma.** There are nonnegative weights on disjoint terminal pairs with incident totals $b_v$. To see this, for any independent set $I$ we have $b(N(I))\ge b(I)$. Otherwise take an inclusion-minimal exception $I$. Every maximum independent set $J$ contains $I$, since $K=J\cap I$ proper would imply
$$
 b(I\setminus J)> b(N(I))-b(N(K))\ge b(N(I)\cap J),
$$
allowing improvement by inserting $I$ and dropping its neighbors. Thus each member of $I$ would contain all of $X$, impossible. The same neighborhood bound now holds for an arbitrary set $S$, by applying it to $I=S\setminus N(S)$ whose neighbors are all outside $S$. Weighted Hall on the bipartite double cover supplies a coupling with both marginals $b$. Average it with its transpose to obtain the assertion.

Send the matching weight on $uv$, divided by $B-a$, along the path to $B_u$, then upward to $\bar B_v$, then along the complementary reversal of the path to $B_v$. The capacity is sufficient even with coincidences. Counting terminal incidences gives $kB\le na$, since every point star is independent. Thus
$$
                    \lambda\ge \frac B{2(B-a)}\ge\frac n{2(n-k)}.        \tag{4}
$$

**With one or two spare points some disjoint pair of terminals already gives a successful ordinary path.** Sample an edge of this matching proportionally to weight. The expected number of root points missed by both terminals is
$$
                   k(1-2a/B)\le kh/n < 1.
$$
Some edge misses none. Its paths delete complementary parts of $X$, insert disjoint exterior sets and concatenate by the preceding rule, toggling every point once. This conclusion is existence of one path. It does not require the given weights themselves to be a path mixture.

## The sharp change at three spare points

For **every $k\ge5$ and $h\ge3$** there are fans of the preceding kind whose supported moves have no successful ordinary path from $X$. They have
$$
              \nu=1,\qquad \lambda=\frac{2l+1}{2l+2},
              \qquad l=\lfloor(k-1)/2\rfloor .
$$
In fact the [complete row calculation](Subdivided-Stars.md#one-ray-with-arbitrarily-large-defect) forces minimum integral defect $l+1$ at strict price. The obstruction concerns the specified moves. In fact any successful ordinary path using them would have to start at $X$, since only points of $X$ can be deleted. Completing the cut can provide additional moves.

Start at $h=3$. Let $s=2l+1$ and work modulo $s$, with $l\ge2$. Put one root point $x_i$ and one exterior point $y_i$ at each index. The terminal $B_j$ contains $x_i,y_i$ just at the indices
$$
                E_j=\{j,j+2,\ldots,j+2(l-1)\}.
$$
Also give it one of three extra exterior points according to a proper three-coloring of the index cycle in step one. This gives the odd rank $k=s$. At $k=s+1$ start again with the $x_i,y_i$ and add one root point with the same incidence as $x_0$. Use **four** further exterior points $A,B,C,D$. At indices $0,1,2l$ use $C,AB,BD$ respectively. At the remaining odd indices use $A$, and at the remaining even indices use $CD$. Consecutive choices are disjoint. The extra root point occurs at zero and the odd indices from three on, precisely where a single exterior point is used. In either case the ground has $2k+3$ points, with exactly $k$ root points.

Two index sets $E_j$ are disjoint precisely at consecutive indices. In the cyclic order of step two they are length-$l$ windows, for which only the two offsets $\pm l$ give disjointness. These offsets become $\pm1$ in the original order. Thus the graph of disjoint terminals is an odd cycle. With all $b_j=1$, every root point occurs $l$ times, the maximum. The two neighbors of $j$ have $l-1$ indices in common, outside $E_j$.

Exchange the points of $X\setminus B_j$ for those of $B_j\setminus X$ starting with $x_{j-1}\to y_j$ and with **last deletion** $x_{j+1}$. The latter lies in the common part of both neighbors. Take the remaining choices in arbitrary order. Declare every traversed union high. All have size $k+1$ and complements of size at least $k+2$, so these choices extend to a cut. Extra exterior points give any $h>3$.

Here is why no recombination of the moves repairs the obstruction. On any supported path from $X$ to $\bar X$, all direct deletions at size $k+1$ precede all complementary ones at size $n-k$. After one of the latter the size is at least $k+2$. Thus the path consists of a direct part and the complementary reversal of another direct part, joined by insertions. Take the last low output of each direct part, or $X$ if that part has no deletion. These outputs are disjoint. Each is a prefix site of some original arm, even when the moves were recombined, since it is the output of a specified deletion.

Every such prefix contains the terminal's root part. Thus neither output is $X$ and the two arms must be neighbors in the cycle. Both prefixes must be complete, since the last point to leave each lies in the other's terminal. The two outputs therefore miss one common $x_i$, which has to be deleted in each direct part. Every supported path uses at least $s+1$ deletions of the distinguished $s$ root points in total. Their aggregate capacity is $s$, proving $\lambda\le s/(s+1)$. The first bound of (4) gives equality.

At $k=3l$ and $h=3$ for any $l\ge2$, the second bound of (4) is also attained by a variant. Use $s=2l+1$ blocks of size three. Put one $x_i$ in each block and one more root point in $l-1$ of the blocks. The terminal $B_j$ is the union of the blocks in $E_j$. Use a distinguished exterior $y_i$ in each block. The same first and last rules and proof give $\lambda=s/(s+1)=n/(2(n-k))$. More generally for any $h\ge3$ take $k=hl$, blocks of size $h$ and distribute $k$ root points with between one and $h-1$ in each block. These bounds are compatible since $2l+1\le hl\le(h-1)(2l+1)$. The same calculation applies.

## Approaching the factor two

For $t\ge3$ take $k\ge2t$ and $n=tk$. Partition the $k$ root points into $t$ groups, each with at least two members. Form $t$ disjoint terminals by giving each group its own additional exterior points up to size $k$. With unit weights $B=t,a=1$. Distinguish two points in each root group, a first and a last. Along each arm delete all the first points outside its group before deleting any of the last points outside its group, using each other required exchange in arbitrary order. Again prescribe just the traversed unions as high.

Two disjoint prefix outputs must be from distinct arms. Each has lost the last point of the other's group, so it has lost **every** first point outside its own group. The direct parts of any supported path together must therefore delete at least $2(t-1)$ first points with multiplicity, against total capacity $t$. This gives equality in (4).
$$
                 \lambda=\frac{t}{2(t-1)}\longrightarrow\frac12 .
$$
In particular the universal factor two in (3) is sharp as a supremum even when only singleton deletions are priced, all paths are regular in the sense of avoiding paired arcs on a common path, and every point of the root is an optimal cut.

## Checking the constructions

[The direct replay](rooted_crossings.py) builds the paired network using just the root, the two endpoints of each oriented deletion and their complements. All comparable endpoints are joined upward. This is exact since intermediate insertions are unrestricted. It checks the terminal graph, point capacities and integral directed flow with the common denominator cleared. For small examples it also verifies the integral paired cut by maximizing an intersecting selection of the low rows. The lower bound on that cut at every size follows directly by the terminal argument above. The unrestricted question is how to force a sufficient family of crossings for some root, or for a [distribution of roots](Paired-Crossings.md#only-one-side-of-the-cut-is-needed), within an arbitrary prescribed cut.
