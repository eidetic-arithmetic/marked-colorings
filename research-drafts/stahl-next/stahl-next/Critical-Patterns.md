# A strict all-site certificate at an adjacent change of winding

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

For the first swap in [the two-order construction](Torus-Winding.md#even-defect-two-fails-for-the-first-swap), **the 57 high sets and the site demands together exclude the full fractional saving**. No further high sets are specified. The optimum restricted to the 481 exposed sites is [exactly eight](Torus-Winding.md#exact-price-when-only-the-exposed-sites-are-required). Every price proof from near and far pairs in these 57 sets alone stops at eight. In particular [every strict graph on the indicated rows needs defect at least three](Torus-Winding.md#even-defect-two-fails-for-the-first-swap). The proof below uses the same names on several tight paths, then tests them at 53 sites of which 31 are unexposed.

For the second jump, a transfer at rank fifteen, even the exposed sites suffice. A signed identity on just 38 adjacent comparisons excludes the saving. Both examples yield explicit balanced graphs at a strict ratio.

The following argument works for any partial family $\mathcal H$ of $m$-sets on $2m$ points with no complementary pair, with $k=m-1$. Suppose there are $2ms+3$ names by total mass, the sites require $ks+1$ each and the union at each $V\in\mathcal H$ has mass at most $ms+1$. For each name add the complements of all the highs where it is absent from the union to its family of sites. Those complements pairwise intersect and each meets every site on which the name occurs. Extend to a maximal intersecting family on the Boolean lattice. The resulting palettes $P_X$ are increasing and complementary and preserve every specified high union. In particular the reasoning permits arbitrary nonnegative real masses.

## Comparisons and forced patterns

Take one list of the highs followed by their complements, calling these two halves high and low. For list entries $X,Y$ write $d(X,Y)$ for their Johnson distance. Define $p(X,Y)$ as the minimum number of changes of half on a shortest Johnson path between $X,Y$ using only the listed entries. Put $p=\infty$ if there is no such path. Compute the values by increasing distance via the possible first steps decreasing the distance by one.

**Lemma.** The Hamming distances of the palettes satisfy
$$
   D(X,Y)=|P_X\mathbin\triangle P_Y|\le 2s\,d(X,Y)+p(X,Y).          \tag{1}
$$

For adjacent highs the intersection contains the palette of their common site, of mass at least $ks+1$. The two high caps give $D\le 2s$. Complementing handles adjacent lows. For adjacent entries of opposite halves, the common site and the common site of their complements are both exposed. Each requires mass at least $ks+1$, giving $D\le 2s+1$. Adding along a minimizing path proves the lemma. In particular the argument so far only needs the exposed sites.

Call $(X,Y)$ critical if $p(X,Y)+p(X,\bar Y)=3$. Since $d(X,Y)+d(X,\bar Y)=m$ and the two Hamming distances sum to $2ms+3$, both comparisons in (1) are exact. A smaller price sum would already rule out the saving.

Every name of positive mass thus gives a bit pattern $f$ on the displayed entries with opposite values at complements. The following restrictions hold.

* If $(X,Y)$ is critical, $d(X,Z)+d(Z,Y)=d(X,Y)$ and $p(X,Z)+p(Z,Y)=p(X,Y)$, then $f(X)=f(Y)$ forces $f(Z)=f(X)$. Otherwise that name would contribute strictly to the slack in the triangle inequality.
* If $X$ is high and $(X,Y)$ critical at distance one, then the site $X\cap Y$ is used exactly when $f(X)=f(Y)=1$. For two highs the equality $D(X,Y)=2s$ together with the upper bounds on their sizes forces the intersection of the palettes to have mass $ks+1$. For opposite halves the equality $D(X,Y)=2s+1$ forces both the common intersection and the intersection of the complementary palettes to have mass $ks+1$. Thus for opposite halves the site $\bar X\cap\bar Y$ is also determined. In each case the indicated site already demands this entire mass.
* Enforce consistency on repeated determinations of a site. The used determined sites and the used highs must form an intersecting family. No used determined site can be contained in an unused high.

Write $\mathcal F$ for the patterns surviving these restrictions. Given weights $w_K\ge0$ on sites, let $C(f)$ be the maximum weight of an intersecting collection of sites each satisfying the following tests. The site is not determined unused, it meets every used high and every used determined site, and it is not contained in any unused high. Every individual name with pattern $f$ contributes at most $C(f)$ to the weighted sum of site loads.

## A test for any partial family

Suppose $\lambda>0$, $u_X\ge0$ on highs and $v_{XY}\ge0$ on pairs of highs obey
$$
     \lambda C(f)\le \sum_X u_X f(X)+\sum_{XY} v_{XY}|f(X)-f(Y)|
                   \qquad(f\in\mathcal F).                       \tag{2}
$$
Put $M=\lambda\sum_K w_K$. If
$$
\begin{aligned}
 m\sum_Xu_X + 2\sum_{XY}d(X,Y)v_{XY}&=kM,\\
 \sum_Xu_X+\sum_{XY}p(X,Y)v_{XY}&<M,
\end{aligned}                                                     \tag{3}
$$
there is no such saving. Indeed sum (2) over all names with their masses and use (1). The left hand side is at least $M(ks+1)$ and the right hand side is strictly smaller by (3). This gives a strict balanced certificate by the finite linear alternative, applied just to the indicated low rows. In the extension argument only the absence of complementary middle labels was required.

## The integer replay for the first swap

Use the high list in order of first occurrence in the first two-order record. [The certificate](winding_strict_9.json) stores $w$ in `sites` by site mask, $\lambda$ in `multiplier`, and $u,v$ as nonzero index-weight lists `high` and `differences` with indices starting at zero. Run `python3 -B winding_all_sites.py` with [the verifier](winding_all_sites.py), [the two-order reader](winding_obstructions.py) and [the two-order data](winding_obstructions.json) in the same directory. Use Python with assertions enabled in both replays.

There are 5,511 distinct forbidden equalities on triples of literals. For the triple $X,Z,Y$ above the bits at $X,\bar Z,Y$ cannot all agree. The verifier branches on the two values of an unassigned high, propagating that two true literals in a triple make the third false. It includes each complementary triple so the rule also treats two false literals. The process branches only after forced choices and retains all possible patterns. Of 2,290 patterns, 196 agree on all repeated determinations among the 107 forced sites, and 179 pass the remaining tests.

For each surviving pattern the verifier computes $C(f)$ exactly on the 53 weighted sites. Form the disjointness graph on eligible vertices and add optima over connected components. At any vertex take the larger of the optimum with that vertex removed and its weight plus the optimum outside its closed neighborhood. This is exact by the two possibilities of an independent set. The 53 weights sum to 104. Inequality (2) holds at $\lambda=16$ with equality on 173 patterns. Seven high sizes and 29 Hamming comparisons occur in it. The final contradiction is
$$
                    14976s+1664\le14976s+1632.
$$
No numerical optimization enters the replay.

## A linear identity for the transfer at rank fifteen

Use the second record of the two-order data. It gives 165 high sets on 32 points. In this case the exposed sites alone suffice. For every permissible name the following identity holds
$$
                    3+\sum_{ij} c_{ij}|f(i)-f(j)|=0 .             \tag{4}
$$
The 38 nonzero coefficients are the entries of [the integer list](winding_identity_15.json) after its first row. In the list the high indices start at zero, in first-occurrence order. Complementary low indices are obtained by adding 165 to their high indices. Each pair is adjacent and critical. The coefficients sum to $-48$, and those on pairs in opposite halves sum to $-55$. Therefore the sum of (4) over the names gives
$$
          0=3(32s+3)-48(2s)-55=-46
$$
by (1) at equality.

Here are precise details of the finite verification of (4). The [replay](winding_transfer.py) imports the path computation from `winding_all_sites.py`. Run `python3 -B winding_transfer.py` beside the same two-order files and the integer list. The critical triples involve 154 of the 165 underlying high indices. It is safe to use only those 154 and their complements. Each oriented entry is a literal true when the name uses it. Forbid the following collections of simultaneously true literals.

* For each critical triple $X,Z,Y$ as above, forbid $X,\bar Z,Y$ and the complementary triple.
* For each determined site $K$, let $\mathcal P_K$ consist of the pairs of literals whose conjunction is its use, from all its determining edges. For each pair in $\mathcal P_K$, forbid that pair together with the complement of any high containing $K$, or with any high disjoint from $K$. Also forbid that pair with the negation of either literal from any other determining pair at $K$. This enforces agreement on determinations.
* For two disjoint determined sites forbid simultaneous truth of one chosen determining pair from each. The preceding agreement makes one choice sufficient.

These restrictions follow from the three pattern rules. The verifier omits a forbidden collection containing two opposite literals and removes duplicates. On this instance there are 293 determined sites and 96,640 distinct forbidden collections of size three or four. Branch on each still unspecified bit after forcing the remaining literal false whenever all others in a forbidden collection are true. The verifier stores consequences of true pairs in a bit mask for the triples. This is just the preceding branching rule. All 8,998 surviving assignments give (4). No choice for a discarded variable is needed since none occurs in (4).

### Why testing each common list separately falls short

Every high needs a [common name on all its facets](Core-Transport.md#transport-of-the-common-names).
For **each** of the 165 highs there is a surviving pattern making
this possible. The replay checks that every forced face has its
determining literals among the 154 indices. For a candidate high
$H$, take all used displayed literals, including complementary
ones, and all determined used sites. If each of these sets meets
$H$ in at least two points, all facets of $H$ can be added to
the family while keeping it intersecting. The replay checks the
pairwise intersections and a disjoint witness for every determined
unused site. Extend to a maximal intersecting family to supply any
unspecified bits. These witnesses are individual names and need
not agree for different $H$. Equation (4) is the simultaneous
obstruction.

## Turning the two tests into explicit balanced graphs

There is a direct construction using only the displayed highs and the sites used above. It also works for any pattern inequality (2) and signed identity (4) with the corresponding point equalities and strict arithmetic. The main observation is that the exact pattern restrictions can be imposed by adding copies of graphs at ratio exactly $k-1$.

Write $g_A$ for membership of a low row in one maximal intersecting family, so $f_X=1-g_{\bar X}$ at a high $X$. It is enough to bound these maximal families when the final row weights are nonnegative. Every intersecting collection extends to one. For a step on listed middle entries use the two high representatives $X,Y$. Give the step a linear expression $U_e$.

* For a step within one half use $U_e=f_X+f_Y-2g_{X\cap Y}$. It bounds $|f_X-f_Y|$ above.
* For a step between halves, write $X\cap Y=\{i\}$. Use $U_e=1-g_{X-i}-g_{Y-i}$. It bounds $1-|f_X-f_Y|$ above since a used face forces its own high and excludes the opposite high.

In either case this bounds the change bit along the step. It is exact for every point family. At equality it forces the stated determinations on the face or faces, by the same two binary inequalities.

For a shortest listed path $C$ from an entry to its complement changing half exactly three times, put
$$
                        B_C=\sum_{e\in C} U_e-1.
$$
This is a nonnegative integer for every maximal family. If $B_C=0$ then the bit changes exactly once, and every step expression is exact. For point families $B_C=0$ because every point changes exactly once on the path. As a constant less a nonnegative weighted sum of the $g_A$, the constant of $B_C$ is $2m-4$ and its row weights sum to $4m-6$. It therefore has defect two and ratio $k-1$.

One can take all such paths $C$ or just paths witnessing the critical comparisons and critical triples used. A critical pair is witnessed by joining a minimizing path to a minimizing path from its second endpoint to the complement of the first. Their lengths sum to $m$ and the changes sum to three. For a triple use the minimizing path via the indicated intermediate entry. Thus if all $B_C=0$, every restriction used in the two replays holds. Any single step in (4) belongs to at least one of these witnessing paths.

For the first swap define
$$
 Q=\sum_X u_X f_X + \sum_{XY}v_{XY}\sum_{e\in C_{XY}}U_e
                      -\lambda\sum_K w_K g_K ,
$$
where $C_{XY}$ is any minimizing listed path. This is nonnegative under the pattern restrictions by (2). It is always at least $-1664$ since every $U_e\ge0$. Take
$$
                              Q+1664\sum_C B_C.                   \tag{5}
$$
It is nonnegative without restriction and has nonnegative row weights when expressed as a constant less a weighted sum. For every point family the inner path sum is the difference of the endpoint bits, since the path is shortest. Point equality in (2) follows also by summing over points. Each point's weighted use is at most $C(f)$, and the sum of the right sides of (2) over points equals $kM$ by (3), which is exactly the sum of weighted point uses times $\lambda$. Hence (5) vanishes on every point family. For $Q$ alone the defect is $M-\sum u=1538$ and the margin of the constant over $k-1$ times the defect is $M-\sum u-\sum p v=32$. Every added $B_C$ preserves this margin.

For the transfer put
$$
                           Q=3+\sum_e c_e U_e .
$$
This vanishes whenever all $B_C=0$ by (4), in particular on every point family. Each $U_e$ lies between zero and two, and $\sum |c_e|=78$. Thus
$$
                              Q+156\sum_C B_C                     \tag{6}
$$
is nonnegative for every maximal family. The added terms cover every negative row coefficient since every step with negative $c_e$ belongs to a witnessing path. Before these additions the constant is $3+2(-48)-(-55)=-38$ and the defect is $-6$. The resulting strict margin is $-38-14(-6)=46$.

In both cases write the final expression as $a-\sum_A b_Ag_A$. Take $b_A$ copies of each row and join all disjoint pairs. The point columns have size $a$ and the bound on maximal families gives independence number exactly $a$. The resulting integer graphs prove the strict price directly.

## Reconstructing the row multiplicities

Run `python3 -B winding_balanced.py`. The [construction](winding_balanced.py)
first runs both pattern verifiers. It next scans all critical triples
in list order. For any uncovered triple it takes a witnessing path
using the first minimizing step at each choice. All triples along
that path, up to permuting the three literals and simultaneous
complementation, are now covered. A final pass covers any missed
critical steps. The terminal vertex of each path is opposite the
first, so when marking triples it suffices to consider the first
$m$ vertices of the path. Rotating the walk across the end
complements the vertices moved to the front, and gives the same
forbidden equality up to negating all three literals.

The function `build` returns the positive multiplicities by row mask.
It also checks the allowed sizes and labels, every point column,
and the following counts. The penalty in (5) or (6) is used once
per chosen path. No minimality of these counts is required.

| Rank | Paths | Distinct rows | Vertices | $a$ | $d$ | $a-(k-1)d$ |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 319 | 217 | 18,073,954 | 8,505,392 | 1,063,170 | 32 |
| 15 | 1,185 | 447 | 10,721,798 | 5,176,042 | 369,714 | 46 |

## An exact alternative with a constant term

The test (2) becomes **necessary as well as sufficient** on allowing a single constant $q$ and replacing (3) by
$$
\begin{aligned}
 \lambda C(f)&\le q+\sum_X u_X f(X)+\sum_{XY}v_{XY}|f(X)-f(Y)|
                                 && (f\in\mathcal F),\\
 kM&=2mq+m\sum_Xu_X+2\sum_{XY} d(X,Y)v_{XY},\\
 M&>3q+\sum_Xu_X+\sum_{XY}p(X,Y)v_{XY}.                           \tag{7}
\end{aligned}
$$
Use $q\in\mathbb R$ and $u,v,w\ge0$, omitting comparisons without a finite path. Assume no opposite comparison prices sum to less than three. Take all sites or any list containing the exposed ones. Use the pattern rules with this same site list. Test (7) excludes the fractional saving for every $s\ge0$ by summing as before.

For necessity form a variable of nonnegative mass for each permitted pattern $f$ paired with each intersecting collection of its eligible sites. Require total mass $2ms+3$, site uses at least $ks+1$, high uses at most $ms+1$ and the displayed pair comparisons (1). Any true solution gives such masses by the pattern rules. Conversely these masses are already a site coloring with the required high union caps. Every assigned site is eligible, so every high containing it has its pattern bit set. No use of an exact high union or a prescribed choice of extensions is necessary for this implication. The variable $s$ can be unrestricted, because adding the same nonnegative mass to all the point patterns with their site stars increases $s$ by that mass while preserving the inequalities. The point patterns are permitted since a point moves at most once on any shortest path, and its site star satisfies every face determination.

Farkas' lemma for this finite system gives (7), taking $\lambda=1$. Indeed use multiplier $q$ for total mass, $u,v$ for the upper bounds and $w$ for the site lower bounds. Vanishing of the $s$ coefficient is the second line. Nonnegativity of every mass coefficient is the first line after maximizing the site payment for that pattern. Strict negativity of the constant upper bound is the last line. The constant then adds $q$ to the expression $Q$ in (5). Its minimum before the path additions is at least $q-M$, so adding $(M+|q|)\sum B_C$ suffices. The resulting strict margin is exactly $M-3q-\sum u-\sum p v$ by the second line of (7). Thus rational certificates again directly give balanced graphs.

### Which disjointness checks survive?

The optimization defining $C(f)$ only needs a particular subgraph of the site's disjointness graph. A projective middle vertex is a complementary pair of $m$-sets. Call it missing if neither member is on the displayed list. Join two projective vertices when they have adjacent representatives in the Johnson graph.

A disjoint pair of sites $K,L$ leaves two points $x,y$. The projective middle vertices of $K+x$ and $K+y$ are adjacent. If either is displayed the two sites cannot both be eligible for one name. The used site on one side would force its own middle set and the other site would force the opposite. Conversely every projective edge gives exactly one pair $K,L$ by intersecting two adjacent representatives and intersecting their complements. The only choice is simultaneous complementation since $m\ge3$. Thus the disjointness edges to consider on eligible sites are exactly those from the **induced graph on missing projective vertices**, restricted further to the eligible endpoints.

In particular if this missing graph has no triangles, the remaining site conflicts form a matching. The missing vertices through any one site form a clique, so at most two are missing and there is at most one incident conflict. In this case $C(f)$ is the sum of eligible weights less the smaller weight on each eligible conflict. If no two missing vertices are adjacent, $C(f)$ is simply the sum of eligible weights. This includes the full cut, where a site can be used precisely when the pattern accepts every middle superset, subject to any additional determinations imposed in the test.
