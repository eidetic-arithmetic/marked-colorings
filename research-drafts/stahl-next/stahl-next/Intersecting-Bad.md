# Two disjoint exceptional pairs are necessary

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Three marks without the top layer

Take $12\le m\le21$ ordinary points and three unit marks. On sites having at most two marks suppose $m-3$ intersecting families supply demand one plus the number of marks. Choose any one available name on each ordinary site. Put $p=m-8$ and write $P(A)$ for the names chosen on ordinary sites avoiding $A$. Call a pair $E$ bad when $|P(E)|>p+1$.

**There are two disjoint bad pairs.** There are no hypotheses on sites with three marks.

Suppose instead that the bad pairs intersect. They lie in a star or triangle. In particular at most one point is incident to more than two bad pairs. We first prove
$$
 |P(\{v\})|\le p+3
$$
for each point incident to at most two bad pairs.

## Counting cores after a deletion

Off $v$ let $N=m-1$ and suppose $r=|P(\{v\})|$ is at least $N-3$. It is at most $N-2$ by budget. For each chosen color take the intersection of its ordinary sites off $v$ as its core. All but at most two points occur in at least $r-N+6$ cores each, since deleting such a point leaves at most $p+1=N-6$ colors. Let $a,b,c,d,e,f$ count core sizes zero through five.

Run [intersecting_bad.py](intersecting_bad.py) with Python 3. It enumerates all six-part compositions of $r$ for $11\le N\le20$ and both possible $r$. Besides the core sum it uses the following tests.

* There are fewer than $r-N+10$ cores of size at least three. Otherwise delete a point in $h\ge r-N+6$ cores. Suppress up to four further surviving large cores on a cycle on the remaining points by the [linear forest argument](palette-growth.md#common-points-of-a-color). Together this removes at least $r-N+10$ names, leaving fewer than the Schrijver requirement $N-9$.
* For $r=N-3$ six cores cannot be suppressed on the original cycle. Six cores of size at least four would suffice, as would four of size five and two others of size at least two. In the second case take the two smaller prescriptions first. The first two edges form a linear forest, allowing repeated edges. At each later size $k$ fewer than $2k-2$ earlier edges cross the cut, so the [extension test](five.md#a-general-cycle-lemma) works.
* Delete the singleton centers of any $N-M\le b$ singleton classes, padding if needed. For $M\ge10$ each remaining empty- or singleton-core class contributes at most $\binom{M-1}4$ by Erdős–Ko–Rado. Original cores of size $i\ge2$ contribute at most $\binom{M-i}{5-i}$. These capacities must cover $\binom M5$. When $a=0$ also use the latter test at $M=N-b\ge5$ after removing all singleton classes.

The only output is $(N,r,a,b,c,d,e,f)=(11,8,1,2,0,0,0,5)$. Here the core sum 27 requires exactly two exceptional points $x,y$, neither in any core. The singleton centers are distinct since otherwise deleting their common center leaves at most $126+5$ memberships for 252 sites. Delete either singleton center. The other singleton class and the empty-core class each supply at least 121 of the 252 sites, since the other large class supplies at most 126. For the singleton class at most $126-35=91$ of its possible sites meet $x$ or $y$. For the empty-core class, use the sites missing the surviving singleton center as well as $x,y$. There are $\binom75=21$ of these and only five singleton-site colors. Thus both singleton classes and the empty-core class occur off $x,y$. The five size-five cores also avoid them. This gives eight colors off $v,x,y$, impossible since the two-mark extension of that triple requires three of the eight available names and avoids every ordinary site off the triple. This proves the singleton bound.

## The signed faces

Apply the [three-mark proof](three-marks.md#what-is-needed-from-the-marked-sites). Its column and two-mark relations hold unchanged, giving $|P(D)|\le p+2$ for triples. Every four-set contains a good pair, so its list has size at most $p+1$. The three consequences in that proof use only those column relations and tight pairs, hence all hold here.

For clarity the following are the common-list bounds in the [dual cells](three-marks.md#one-extra-symbol) when there is no cone. Write $s$ for total face size. The common size including the comparison symbol must be less than $m-s$. Only sides of size at most four need checking.

* At sizes eight and seven the original argument applies using the four-set bound. At six one side contains a good pair, even for two triples since two disjoint bad triangles are impossible. The original sign argument at equality therefore applies.
* At five one side contains a good pair, including a triple opposite a pair. At four either there is a triple, with bound $p+2$, or two disjoint pairs, one good.
* At three a triple suffices. For a pair opposite a singleton, either the pair is good or the singleton has bad degree at most two. The ordinary bound is thus at most $p+3$.
* At two either a pair contains a point of bad degree at most two or one of the singleton sides has that property. At one use the whole budget $p+5$.

This gives strict inequality after allowing the comparison symbol at sizes one through five. The target uses at most $p+6<m$ symbols. Alternating parity gives the contradiction.

## Six units

In the [degree-three extraction](Common-Realization.md#three-observations) at six units and $18\le n\le27$, **at least $N-2$ names are recovered**, where $N=n-6$. Otherwise pad the recovered names to $N-3$. They cover every ordinary, one-mark and two-mark site. Fix the same ordinary coloring throughout. Take disjoint bad pairs $E,F$ by the theorem. At every triple of marks $T$, the site $T\cup E$ can use at most $(N-3)-(N-6)=3$ recovered names, since it avoids all ordinary sites off $E$. It needs four. The same applies to $F$. Taking complementary triples forces disjoint positive residual sites, impossible with at most seven residual names and minimum positive demand four.

Hence the six-name remainder is excluded. A nonempty remainder in a first failure now costs four or five. Empty remainder is still possible in this test.

## Rigidity with five names left

Suppose exactly $N-2$ names have been recovered. Form $P(E)$ now using **all** recovered incidences on ordinary sites off $E$. There is at least one recovered name absent on every ordinary site. Indeed a marked facet takes six distinct names and only five remain. Let $J$ be the set of all such absent recovered names.

For each ordinary pair $E$ with $|P(E)|\ge N-6$, let $U_E$ be the marked triples whose sites over $E$ were exhausted by extraction. When $E,F$ are two disjoint such pairs, exactly one of $T\in U_E$ and $T^c\in U_F$ holds for every triple $T$ of marks.

Indeed the two sites cannot both remain positive. If exhausted, each uses four recovered names outside its ordinary list. There are at most four available, so it takes them all, including $J$. Thus the two cannot both be exhausted either. In particular the sets $U_E$ propagate by the involution $U\mapsto\{T:T^c\notin U\}$ along the disjointness graph of the indicated pairs. On any component containing an odd cycle, all vertices have the same ten triples, one from each complementary pair. At every vertex with nonempty $U_E$, the ordinary list has size exactly $N-6$ and all exhausted triples there use the identical four names.

For any recovered name in $J$, a site carrying it with marked part $D$ must meet every ordinary pair $E$ for which some triple of $U_E$ avoids $D$. Thus the graph of those pairs has a vertex cover of size at most $5-|D|$. In particular a matching of four of those pairs forbids that name on the entire two-mark column $D$ when $|D|=2$. This is a restriction on the full extracted supports. The three-mark theorem above uses a smaller budget and does not itself force a nonempty graph here.
