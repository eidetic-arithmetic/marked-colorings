# Simultaneous comparisons on all layers

**Jason Gray and Nick Etz**

Research, construction and checking assisted by OpenAI models.

[Extra vertex](Apex-Cuts.md#the-dichotomy) · [Missing faces](Pair-Gradient.md#a-binary-span-suffices) · [Intersection payments](Meet-Transport.md#adding-the-rows-without-increasing-the-maximum) · [Lifting signs](Signing-Lifts.md)

Let $n=2k+h$, $h\ge1$. Choose the low member of each complementary pair in $k\le |S|\le n-k$, including all $k$-sets. The other members are high. Neither class has to be closed under inclusion. Let $1\le r<k$ and put $b=n-2r-1$, so $b=h+1$ in the last residue.

We describe an exact test which records **where a name can lose an exchange**. The test allows signed intermediate coefficients and arbitrary partitions of overlaps. At the boundary it identifies the individual comparisons that can occur in an optimum, including equations forced by combining many different comparisons. A high set may be used as an interior reading of a comparison, even when its complement is used as a final low row elsewhere.

## One identity for two kinds of exchange

A name is an increasing bit $f$ with $f(\bar A)=1-f(A)$. The point names are $f_i(A)=[i\in A]$. At distinct high vertices $V,W$ write $x=f(V)$, $y=f(W)$. Use formal row symbols $[S]$, with $[S]f=f(S)$. Let $\delta_f(e)$ be one if the requested relation of the bits fails, zero otherwise.

* **Agreement.** Require $I=V\cap W$ in the band. Start with
  $$
  \mu_e=2[I]+[\bar V]+[\bar W],\quad b_e=2,\quad
                    G_e=xy-f(I).
  $$
* **Disagreement.** Partition $V\cap W=P\sqcup Q$, allowing empty parts. Require $A=V\setminus P$ and $B=W\setminus Q$ in the band. They are disjoint and partition $V\cup W$. Start with
  $$
  \mu_e=2[A]+2[B]+[\bar V]+[\bar W],\quad b_e=3,\quad
                  G_e=x+y-xy-f(A)-f(B).
  $$

For **each** high interior reading $H$ among $I$ or $A,B$, replace $2[H]$ by $-2[\bar H]$ and decrease $b_e$ by two. Now all symbols are low. In each case
$$
       \mu_e f=b_e-\delta_f(e)-2G_e(f),\qquad
       \mu_e\mathbf1=2b_e,\qquad G_e(f)\in\{0,1\}.                 \tag{1}
$$
The first two equalities are direct expansion. For the last, if either disjoint piece carries the name then its end does too, and the two pieces cannot both carry it. Each $G_e$ vanishes on all point names. With $M_{C,D}=f(C)f(D)-f(C\cap D)$ the losses are $M_{V,W}$ for agreement and $M_{\bar A,\bar B}-M_{\bar V,\bar W}$ for disagreement. The latter identity uses equality of the two unions.

Thus a split with both pieces low costs the same regardless of the split. If only $V\setminus W$ is known low, one may take $P=V\cap W$ and $Q=\varnothing$, giving $2[V\setminus W]+[\bar V]-[\bar W]$ with $b_e=1$. If both differences are low the two orientations average to $[V\setminus W]+[W\setminus V]$.

Optionally add a vertex $N$ with fixed bit one and request agreement with $V$. Here $\delta_f=1-x$, $\mu_e=-[\bar V]$, $b_e=0$, $G_e=0$. Equation (1) holds with the one change $\mu_e\mathbf1=-1$.

## Price and losses

Let $j_e=\sum_i\delta_i(e)$, the size of the symmetric difference for agreement and its complement for disagreement. At the extra vertex it is $|\bar V|$. Use
$$
     c_e=j_e-b_e-r[\,N\in e\,].
$$
All $j_e$ are positive, and $c_e\ge0$. With a low intersection the two high ends each have to contribute a new point. With two low pieces in a split the overlap has size at least two and the union omits a point, since the pieces cannot be complementary. With one low piece the overlap is nonempty. The other cases are immediate.

Use any list of comparisons, with nonnegative weights $w$. Require that the minimum failed weight over **all** bit assignments to the high vertices be $R>0$, attained by every point. Set
$$
  v=\sum_{e\ni N}w_e,\quad \mu=\sum_e w_e\mu_e,\quad
  a=\sum_e w_e b_e-R,\qquad d=2R-v.
$$
Then
$$
 \begin{split}
  \mu f+2\sum_e w_eG_e(f)&\le a,\qquad \mu f_i=a,\qquad
                        \mu\mathbf1=2a+d,\\
  a-rd &= bR-\sum_e w_e c_e .                                     \tag{2}
 \end{split}
$$
Indeed add (1) and use $\sum_e w_e j_e=nR$. If the **net** coefficients of $\mu$ are nonnegative, every intersecting selection has weight at most $a$ by extension to a maximal intersecting family on the cube. A positive margin in (2) rules out a saving. In fact, for a saving of mass $u(N)-2r-1$ with low demands $u(L)-r$, summing the first inequality over the names would give
$$
           2\sum_e w_e\int G_e\ \le\ \sum_e w_e c_e-bR.             \tag{3}
$$
The demands here are lower bounds, and the integrals count names with their multiplicities. The nonnegative parts dropped from (3) are the weighted row surpluses and the aggregate payment in excess of $R$ per name.

There is no need to reserve these losses for just one construction. If a list of [exchange payments](Exchange-Payments.md) has excesses $J_t(f)$ over point loads and
$$
                  \sum_t a_t J_t(f)\le2\sum_e w_eG_e(f)
$$
for every name, add the corresponding rows with weights $a_t\ge0$ to (2). Check the final coefficients only. The gain in margin is the sum of their individual margins with those weights. This includes pointwise implications where the same comparison certifies several steps but its loss is charged only once.


## An exact test, including which exchanges are forced

Normalize $R=1$, require $\mu\ge0$, and minimize $\tau=\sum_e c_ew_e$ over the point and assignment conditions. When feasible the minimum exists since $\sum_e j_e w_e=n$. Its dual seeks the largest $t$ with nonnegative masses $m_z$ on arbitrary assignments, nonnegative low row variables $\ell_L$, and $s\ge0$ such that
$$
  \sum_z m_z=ns+t,\qquad
  \sum_z m_z\delta_z(e)+\mu_e\ell\le s j_e+c_e\quad(e).           \tag{4}
$$
In the usual dual the subtracted point multipliers $s_i$ are unrestricted. Increase them to a common $s\ge0$, adding the differences as masses on the point assignments. This leaves every slack and the objective unchanged.

**Theorem.** With all comparisons and the extra vertex, $\tau\le b$. At $\tau=b$ the optimal dual objects are precisely simultaneous fractional savings on this cut, with point weights $s+1$, read on the high vertices. The slack at each comparison is exactly $2\int G_e$. Integral data give the integral version.

To prove the upper bound, for disjoint lows $L,K$ take the two edges to $N$ from $\bar L,\bar K$ and the disagreement on $\bar L,\bar K$ with one whole end retained and the other reduced to a difference. Its row is $[L]+[K]$, $b_e=1$. This unit triangle has zero net row vector, minimum one at every point and cost $b$. Such triangles exist and cover all edges to $N$ since every low row misses a $k$-set. At $t=b$ each inequality on the triangle is tight and each positive assignment pays once. Give low rows the complementary bits of their high partners. The low bits at $L,K$ cannot both be one. The edges to $N$ give the exact low masses
$$
                   m(L)=(s+1)|L|-r+\ell_L.                         \tag{5}
$$

We check that each positive assignment extends to a name keeping **all** these bits.

* For $L\subsetneq K$ low, the agreement on $\bar L,\bar K$ has row $[L]-[K]$ and $b_e=0$. Its cost in (4) is bounded by $m(K)-m(L)$, so every bit is increasing on this pair. Complementation gives the same for nested highs.
* A low contained in a high is covered by the disjointness check against the complementary low.
* For disjoint highs $V,W$ use the split with both retained. Its row is $-[\bar V]-[\bar W]$ and $b_e=-1$. The agreement of the two bits has mass at most $m(\bar V)+m(\bar W)-(ns+b)$ by (4) and (5). This already lower bounds the mass where both low bits are one. Hence at least one of the two low bits is always one. This handles a high contained in a low.

The active sets are now intersecting, since the complement of an active set is inactive and all readings are monotone. Extend the active sets to a maximal intersecting family. The complements protect all inactive readings.

Conversely, equalize point weights by adding stars to any saving, enlarging the common weight to at least one. Use (5) to define $\ell$. Integrate (1), using the point identities and the total row coefficient $2b_e-[N\in e]$. This gives
$$
        s j_e+c_e-\sum_z m_z\delta_z(e)-\mu_e\ell=2\int G_e.        \tag{6}
$$
This proves feasibility and both assertions about the slack. All arguments preserve integrality in the correspondence when $s$, the masses and row data are integral. Rational witnesses exist at a real feasible optimum by finite linear programming.

**Support consequence.** At $\tau=b$ a comparison $e$ occurs with positive weight in some optimum if and only if **every** fractional saving has zero loss on $e$. One optimum simultaneously covers all such comparisons. For if $e$ occurs, complementary slackness gives the necessity. If it never occurs, decrease $c_e$ by a sufficiently small positive amount. The minimum remains unchanged by inspecting the finitely many vertices of the primal polytope. The new dual optimum gives positive slack on $e$ for the old problem. Finally average the finitely many desired witnesses. The same argument with the row inequality shows that a low row can have positive net coefficient in some optimum exactly when its surplus always vanishes.

Thus even in the presence of signed intermediate rows, one can seek many forced comparisons separately and use their equations on a **single** name. A strict minimum below $b$ excludes the fractional problem. At equality an integral solution of (4) with $t=b$ is required for an actual saving. No rounding assertion is used.


## A whole family of split equations at one price

For fixed $V,W$ use only splits in which both pieces are low. Set $S_e=\ell_A+\ell_B$ and $D_e=\int G_e$. Then
$$
                      S_e+D_e\quad\hbox{is independent of the split}.       \tag{7}
$$
Indeed $|A|+|B|=|V\cup W|$ and the common target for $f(A)+f(B)$ is $x\lor y$. Consequently if any one split has zero loss and both its pieces have zero surplus, **every** such split has the same properties. It suffices to exhibit an optimum using that split with positive net coefficients on the two pieces. In particular this applies to any optimum made of comparisons with individually nonnegative rows and no extra vertex.

At zero loss every name satisfies $f(A)+f(B)=x\lor y$. For two splits the difference of the two left sides is in $\{-1,0,1\}$, hence testing it modulo two loses nothing. More quantitatively, for pieces $A,B$ and $A',B'$,
$$
       |f(A)+f(B)-f(A')-f(B')|\le G_e(f)+G_{e'}(f).               \tag{8}
$$
Reversing a partition of the overlap yields
$$
           n_P(V)-n_Q(V)=n_P(W)-n_Q(W),
              \qquad n_P(V)=f(V)-f(V\setminus P).
$$
Exchanging just $i,j$ between two pieces $L+i,M+j$ gives
$$
                 f(L+i)-f(L+j)=f(M+i)-f(M+j)
$$
for disjoint cores, possibly of different sizes. This includes the [two-point equation](Pair-Gradient.md). More generally the two partitions need have no parts in common. Linear combinations over **any field** can force further four-term equations wherever each side is a disjoint pair. Each split used may itself come from a different optimal system. The common requirement is the single assignment $f$.

### A simultaneous test with a loss budget

Use one row for each split difference (8). Choose a collection of required four-term rows with disjoint pieces on each side. Suppose names of total mass at least $\eta$ must each violate some required row. For instance one can use the [common lists on the central interface](Pair-Gradient.md#the-resulting-cut-obstruction). Assign nonnegative weights $p_{ee'}$ to differences, with $\sum_{e':\,ee'\text{ used}}p_{ee'}\le w_e$ counting both orientations together. If deleting differences of total weight less than $\lambda$ leaves the required rows in the span, then
$$
                       \sum_e w_e c_e\ge bR+2\lambda\eta             \tag{9}
$$
is necessary for a saving. Indeed each such name violates differences of total weight at least $\lambda$. Sum (8) and apply (3). This also works with any row space test in place of the sufficient span condition, provided that satisfying the surviving equations forces all the required ones on a name.

For two low-piece splits of the same pair the budget can also be read directly from (7), including on a split omitted from the price system. In (3) retain the surpluses on any uncancelled rows. The part $2w_e(D_e+S_e)$ covers $w_e$ times the sum of the losses of **any two** low-piece splits, by nonnegativity. This permits a pair test with both lists of pieces, using one comparison weight. As always, charge each available unit of surplus at most once.

## Ordinary certificates included

Call an agreement near and a disagreement far. In the next two examples we give the cost of the displayed weights.

**Directed deletion path.** On a [successful path](Cut-Paths.md) starting at $A$, take the $k$ high visits just before deletions. Consecutive highs have low intersection equal to the low set just after the first deletion and before the next insertion burst. Use these consecutive near comparisons. For the sole far comparison between the first and last high use the asymmetric split whose low sites are $A$ and the set just after the last deletion. The first burst consists of exterior points still present at the last high, and the last original point is the only original point still present there. Consequently these two low sites partition the union of the first and last high. All comparison weights are one. Every point changes at most once on the near path, so each point pays exactly one around the cycle of requests with one disagreement. This gives $R=1$, $a/d=k$ and cost $h-1$.

**Arbitrary all-low circular partition.** Let its rank be $p$ and read the $2p+1$ low windows in the circular disjointness order. Take their complements as high vertices. Consecutive high vertices admit a difference comparison. If the consecutive low windows are $A,C$, their disjointness gives $A^c\setminus C^c=C$ and $C^c\setminus A^c=A$. Use unit weights on this odd all-disagreement cycle. Each point belongs to $p$ of the old windows, an independent set. Therefore every point pays exactly one, the minimum. The row construction puts mass two on each old window and has ratio $p$, with cost $n-1-2p$. This works for any cyclic order and any number of nonempty blocks, provided the windows are in the band.

## Sparse strict examples at every width from two on

For every $k\ge3$, take the [two-spare five-ball construction](Five-High-Balls.md#realization-in-every-rank). Prescribe only its exposed high balls and the low rows used by its certificate. To increase $h$, append $h-2$ clones of an arbitrary old point by including them exactly where that point occurs. Intersections, differences, complements and disjointness of lifted sets are images of the original operations under the pullback of the point-identification map. All new point columns equal the original chosen column. All rows still lie in the enlarged band, and lifted signs give no complementary contradiction. The rank and signed payment ratio are unaffected. Thus the ratio remains $k-3/4>k-1$ for every $h\ge2$.

No successful directed path can use only the exposed highs. Consecutive high visits would project back to distinct adjacent middle sets and stay within one old ball. They are distinct because a deleted point cannot be reinserted, and points of the base set change at most once along the projected path. A point with clones cannot be deleted before the next high visit, since the whole group must agree there and no point can change twice. Thus the $k$ high visits would project to a Johnson geodesic of $k-1$ edges in one old ball. Its diameter is at most $k-2$ by the ball conditions.

No all-low circular partition of rank at least $k$, in any order, can use only the exposed low rows. Distinct blocks have distinct membership columns on the circular windows, so all clones would lie in the same block as the original point. Delete them from that block. The resulting partition still has the same rank and distinct nonempty blocks on $2k+2$ points, so has rank $k$ and just one double block. Its $k$ windows containing the double block are consecutive middle intervals in the underlying cyclic order. Their complements would be a Johnson geodesic of $k-1$ edges among the old exposed high balls, impossible as above.

Finally, for the original comparisons with low intersections, two low pieces or two low differences, write $W$ for the total disagreement weight. If each near component has a pairwise intersecting family of exposed sites, no admissible far between its vertices can use only those sites. Independently uniform component bits then give $R\le W/2$. At size $k+1$ and $h\ge3$, (4) of [High-Cut-Metric](High-Cut-Metric.md) gives $a/d\le k-(h-1)/2\le k-1$. Hence fixed small branches and disconnected intersecting site families cannot produce strict savings exclusions at these widths. Larger lifted rows bypass this counting obstruction.

## Two lifts together at fixed width

Add fresh $x,y$ and increase the rank from $k$ to $k+1$ at the same $h$. Omit the extra vertex. Suppose an old comparison system has minimum $R$ attained by the old point columns, and fix any minimizing assignment $s$. One lift represents $V$ by $V+x$ or $V+y$ according to $s_V$. The opposite lift makes the other choice. Require both lifted high copies to be high, every old interior reading to retain its sign on both one-point lifts, and each bare old high set that serves as the intersection of its two copies to be low. These partial signs are consistent since one-fresh-point complements restrict to original complementary signs, and the bare sets have neither fresh point, whereas their complements have both.

For an old agreement compare copies with the same fresh point. For an old disagreement compare copies with opposite fresh points. If the first-lift endpoints fail this requirement, insert one near comparison from the second endpoint to its opposite-lift copy, then compare the suitably decorated old endpoints. The added near comparison has the bare high set as its low intersection in the new cut. The original comparison remains valid. A shared fresh point extends the near intersection, and opposite fresh points extend the designated disjoint far sites. For an interior reading that was high use the signed rule (1). If there are negative coefficients, average this construction with the one interchanging $x,y$. Each old coefficient now occurs half on each copy, so old cancellations hold and the added agreement rows are nonnegative.

The additional near weight is exactly the old cost of $s$, namely $R$. Every arbitrary assignment pays at least the original request cost on the first-lift endpoints, since the request is the parity of the substituted requests. Every old point still pays $R$, and each fresh point pays $R$ from copy swaps. Thus the new minimum is $R$, the far weights are unchanged, and the load increases by $2R=d$, increasing the ratio by one.

This operation iterates. To add any number of pairs in one construction, decorate each vertex by one point from each pair according to an independently chosen old minimizing assignment for that pair. On an edge, flip the mismatched decorations at one end one pair at a time before the decorated comparison. Prescribe the signs on all complete decorations by projection, and make all intermediate intersections missing a single pair low. Their complements have both points of that pair, so these prescriptions are compatible. Average over all interchanges within fresh pairs if cancellations are needed. Each old point pays $R$ on the decorated comparisons. Each fresh point pays $R$ on swaps of its own pair. The parity argument still bounds the cost below by the old one. Thus adding $p$ pairs increases the load by $2pR$ and preserves the defect and the strict margin.

The combination can be essential. On ten old points take the five radius-zero centers
$$
01257,\quad03479,\quad23569,\quad14589,\quad13678.
$$
They are the $m=5$ five-ball centers. Every pair meets in two points and every old point belongs to two or three centers. Put a far comparison of unit weight on every pair, giving $W=10,R=4$. Take $s$ to be the point-0 signing and lift with fresh points $x,y$, making the new rank five. One lift uses $x$ on the first two centers and $y$ on the other three. The opposite lift reverses these choices.

Either single lift has no near comparisons. Far comparisons exist only across its two fresh-point classes. A same-class pair meets in three points, so its union has size nine and cannot partition into two low sites of size at least five. The differences themselves are too small as well. Across the classes the intersection has size two and a split is allowed. Therefore the entire available signed graph on either single family is bipartite with only disagreement requests and has minimum zero for every choice of weights.

In the union, the swaps for the four same-class old pairs are near comparisons. The transported certificate has four agreements, ten two-piece disagreements and $R=4$, so $a=34,d=8$, and $a/d=17/4>4$. The union of the two displayed high families has Johnson graph consisting of five disjoint edges, so admits no high geodesic of length four and cannot support an all-low partition at the new rank using only exposed rows. Here both copies are essential for this graph construction. The [standalone replay](verify-signed-band-lifts.py) checks the signed minima, row point loads and exact maximum intersecting weight for this example.

## Replay

Run `leancap-run python3 -B band_comparisons.py` and
`python3 -B verify-signed-band-lifts.py`. The [first check](band_comparisons.py)
tests (1) on 2,640 intersection cases and 16,410 split cases,
including 4,830 with both interior readings high. It compares
14,250 pairs of splits on all 2,646 increasing self-dual bits on
six points. It also recovers the 2,640 distinct restrictions to
sizes two through four from the three pair tests, then all 2,646
bits on the full interior using a cut with 21 disjoint pairs of
high sets. The [second check](verify-signed-band-lifts.py)
finds 27 distinct low rows of total mass 76 in the example and
maximum intersecting mass 34.
