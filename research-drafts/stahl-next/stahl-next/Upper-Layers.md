# The common degrees at order 27

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result and hypotheses

**Order 27 cannot be the first failure.** Suppose otherwise. Use a minimum-order, minimum-mass first failure of the [rank-five residue-four price](five.md#theorems), with maximal classes and the [preferred choice at six marks](ordinary-paths.md#a-choice-at-six-marks). The [mass and multiplicity reductions](one-double.md#theorem), [five-mark exclusion](rainbow-greedy.md#result), [ten-unit exclusion](Ten-Units.md) and [other weight exclusions](Coexistence.md#order-27-with-nine-units-is-impossible) at 27 leave $z=6,7,8$ unit marks. There are $m=27-z$ ordinary points and $b=18+z$ colors. A site with $i$ marks needs $1+i$ colors.

We use the [transversal pair classification](thirtytwo.md#the-ordinary-part-of-a-class). A site containing a transversal pair of a color is forced in that color. In $O_{tk},M_{tk}$ the pairs form a star centered at an ordinary or marked point, with $t$ leaves of which $k$ are marked. Write $D_k$ for a triangle with $k$ marks. Enter a lone crossing pair at the ordinary end. Write $O_{00}$ for no pair and HM for Hilton–Milner, the stars with five leaves.

The ordinary transversal pairs form a [simple graph $G$ with colored edges](thirtyfour.md#which-colors-can-close-a-triangle). Write $E$ for its number of edges, $d_i$ for its degrees and
$$
 X=\sum_i(d_i-4)_+,\qquad B=\sum_i(2-d_i)_+ .
$$
One interval in each of these three quantities applies **simultaneously** to every mark and every pair of marks. There is a second restriction on degrees. At a vertex $v$, pack the ordinary stars centered there having at least two ordinary edges. If $p_v$ edges are packed then
$$
 \sum_v(d_v-4-p_v)_+\le
 \sum_{\text{ordinary stars}}(\mathbf1_{t<5}e+\mathbf1_{e=1})
 +2\sum_{\text{triangles}} e ,                                      \tag{1}
$$
where $e$ counts ordinary edges in a color. Indeed at most four edges arrive as leaves of ordinary HM stars. Their exceptions all contain $v$, so the [four-exception bound](thirtyfive.md#four-distinct-intersecting-exceptions) applies. A [repeated exception containing an ordinary point](thirtyfour.md#which-colors-can-close-a-triangle) would have the same center in both copies and would repeat an edge. Every remaining unpacked incidence is paid on the right. It matters to keep (1) at the same vertex as the degree used in the independent-set count.

## A mark and its groups

Fix a mark $y$. Each color having ordinary transversal neighbors there gives one group of these neighbors. Group sizes are at most four by [repair](repair.md#one-exception). Let $c_j$ count groups of size $j$, $r=\sum j c_j$ and $s$ count ordinary edges in the group colors. Thus $s\le4c_1+c_2$. Remove those edges from $G$, leaving $H$ with $e=E-s$ edges. A removed edge cannot make its color pay a second time on a four-set through the mark. Every remaining edge belongs to a color with no group here.

By [simultaneous deletion](Shared-Crossings.md) there are at most two hits per point and at most four double hits. In particular $r\le m+4$. Let $h$ be the number of doubles, $U$ the unhit set of size $u=m-r+h$, and $v=r-2h$ the number of single hits. Write $b_i$ for the numbers of single hits in the groups, dropping zeros. Enumerate by removing $2h$ entries from the groups, allowing extra choices. Necessarily $h\le r-\max\{j:c_j>0\}$ when there is any group. With a prescribed pair of coincident singleton groups take $h=1$ and remove just those two groups. Every other group is disjoint from all others by the same deletion bound.

Call a four-set saturated if it meets two or more groups. The group excess over demand two is exactly
$$
 A=\sum_j c_j L_{m+1}(j)-2\binom m4+2\binom u4+
 \sum_i\left(\binom{u+b_i}4-\binom u4\right),\qquad
 L_{m+1}(j)=\binom m4-\binom{m-j}4 .
$$
Indeed the last two terms count the residual demand. All further color incidences on saturated sets are wasted.

### Counting exposed endpoints

Let $x$ count endpoints of edges of $H$ outside $U$ with multiplicities and let $g$ count edges inside $U$. Then
$$
 x\ge\max(0,\ 2(m-u)-B-2s,\ 2e-4u-X,\ e-g).                       \tag{2}
$$
The first degree bound loses at most two incidences per removed edge. For the second use at most $4u+X$ incidences in $U$.

Assume first $u\ge6$. The [saturation count](ORDER28.md#saturation-with-the-actual-number-of-single-hits) gives at least
$$
 w=(m-4)h-\binom{h+1}2+\sum_{i<j} b_i b_j
$$
saturated four-sets per edge, counting each set only once per color. Use the actual single-hit counts here, before the majorization in that argument. A transposition can move all vertices of the color into $U$. For a star on $\ell$ edges count sets containing its center, one leaf and two outside points meeting a double hit or two different single groups. Also allow the center, two leaves and one double hit. This gives coefficient $m-1-\ell+(\ell-1)/2\ge m-4$ on $h$ after dividing by $\ell$. A triangle with two of its three vertices selected gives coefficient $m-3$.

For an additional rate per exposed endpoint use
$$
 W(a,j)=\binom{a-1}3-\binom{a-1-j}3,\qquad
 T(a,j)=\binom j2\binom{a-2}2-2(a-3)\mathbf1_{j=3}.
$$
These count four-sets containing an edge of a star on $j$ leaves or of a clique on $j\le3$ vertices. Compute an upper bound $N$ on the unsaturated part of a color as follows.

* For a star centered inside $U$, take $t$ leaves outside, $p=\ell-t$ inside and use $F=W$. For a triangle take $t$ vertices outside, $p=3-t$ inside and use $F=T$. In either case use the maximum of
$$
 F(u,p)+\sum_i[F(u+b_i,p+d_i)-F(u,p)]
$$
over $0\le d_i\le b_i$, $\sum_i d_i=t$. A vertex on a double hit cannot occur in an unsaturated set. Move such vertices first to free singles and then, if necessary, to free points of $U$. This can only increase the count, and corresponds to first transferring $(t-v)_+$ from $t$ to $p$. The single-hit group contributions are disjoint after the subtraction.
* For a star centered outside $U$, take $t$ leaves outside. Unsaturated sets can use just $U$ and the group of the center if singly hit. With $b_*=\max b_i$ use $W(u+b_*,\ell-t+\min(t,b_*-1))$, or zero with no single hits.

For each choice with positive exposed count $j$ subtract $N$ and $\ell w$ from the full count and divide by $j$, taking the floor. Here $\ell=3$ for a triangle. The exposed counts are respectively $t,2t,\ell+t$. Take the minimum over all choices, or zero if empty, and raise to at least zero. Denote this rate by $l$. The resulting gain on saturated sets is at least $we+lx$.

For $u<6$ set $l=0$. Thin the original groups to total $m-6$ and use the [earlier minimum](ORDER28.md) for $w$, allowing all double counts and filling the largest remaining groups first. Thinning only loses saturation.

### A further count on unsaturated four-sets

On sites made of one single hit and a triple in $U$, every color after the first ordinary edge color is wasted. For a color with $a$ ordinary edges put $\nu=\binom a2$ on a star, or $2$ on a full ordinary triangle and zero on a one-edge triangle. Use $\nu'$ after restriction to $U$. Then $\nu'\le\nu$ and $\nu'\le 2a'$ with $a'$ the number of retained edges. On triples in $U$ the total edge-color count is exactly $g(u-2)-\sum\nu'$. The number of triples with any edge is at most $\binom u3-I(u,g)$, where $I$ is the [integer lower bound on independent triples](paired-marks.md#counting-the-shortfall). Write
$$
 R(g)=g(u-2)-\binom u3+I(u,g),
$$
using zero in place of $u-2$ if negative. The additional waste is therefore at least $v(R(g)-\sum\nu')_+$.

For a nonnegative integer $\gamma$, separate **one bonus per remaining color**, $\gamma(2a-\nu)$. After subtracting the bonuses, the additional waste is at least
$$
 -2\gamma e+\max\{\min(\gamma,v) R(g),\ vR(g)-2g(v-\gamma)_+\}.
$$
For the first alternative use just $\min(\gamma,v)$ copies of the inequality. For the second use all $v$ and $\sum\nu'\le2g$. Sum the bonuses over the marks in the class bills. A color giving groups at $j$ marks earns its bonus at exactly $z-j$ marks.

Together the lower bound after subtracting bonuses is
$$
 A+(w-2\gamma)e+\min_{0\le g\le e}
 \left\{l\max(x_0,e-g)+
 \max\{\min(\gamma,v) R(g),\ vR(g)-2g(v-\gamma)_+\}\right\},         \tag{3}
$$
where $x_0$ uses the first three terms of (2). The last maximum is nondecreasing in $g$, extending even through infeasible edge counts. Indeed $R$ is a maximum of affine functions with nonnegative slopes, since the prices in $I$ range from zero through $u-2$ for $u\ge3$. Also $R(0)=0$. For $\gamma\ge v$ the maximum is $vR$. Otherwise it is $\gamma R+(v-\gamma)(R-2g)_+$, and the positive part is convex and nonnegative with value zero at the origin. Hence the inner minimum is nondecreasing in $e$ and $x_0$. For a smaller $e$ one can truncate $g$ to $e$. For an interval $[a,b]$ on $E$, use $e_0=(a-s)_+$ in this minimum and the upper limits on $B,X$ in $x_0$, optionally capping $x_0$ at $2e_0$. Minimize the separate linear term at an endpoint of $[e_0,b-s]$.

### Where the remaining edges must pay

For $\gamma=0$ there is a second bound. Keep just $e_0$ edges of $H$. This can only lower excess. The exposed count on these edges still satisfies (2) with $e=e_0$ if we subtract $2(b-a)$ from the term involving $B$. Denote the first three terms' maximum after this adjustment by $x_1$.

Let $g$ of the kept edges lie in $U$ and suppose $u\ge6$. The minimum cost $D(m,u,e_0,g)$ counts edge-color payments outside the four-sets of $U$. Start at zero with no edges. For each star with $j$ edges and $k$ surviving in $U$ add $W(m,j)-W(u,k)$ to the cost with $j,k$ fewer edges, and minimize over all $j\le5$, $0\le k\le j$. A triangle with zero, one or three surviving edges costs at least the three-leaf star with the same counts. Indeed $T(a,3)-W(a,3)=a-4$, and the difference vanishes with zero or one surviving edge. Partial triangles are stars.

For a single hit $a$ let $t_a$ count neighbors in $U$ among kept edges. With $t=\sum t_a$ we have
$$
 t\le\min(uv,\ e_0-g,\ 2(e_0-g)-x_1).
$$
The last bound counts endpoints in $U$ outside its induced graph. The uncovered demand on sites using that single hit and a triple of $U$ is at least $I(u-t_a,g)$. The code checks that the latter function is decreasing in $t_a$ and discretely convex, so use the greatest allowed $t$ and balance the $t_a$.

Now write excess as payments minus demand plus uncovered demand. The uncovered demand on four-sets in $U$ is at least $2\binom u4$ minus all payments there. After cancellation we obtain
$$
 \sum_j c_j L_{m+1}(j)-2\binom m4+2\binom u4
 +\min_g\left\{D(m,u,e_0,g)+\sum_a I(u-t_a,g)\right\}.            \tag{4}
$$
Take the larger of (3) and (4) before minimizing over the original possible double hits. Sometimes the checker skips (4). Both counts are implemented in [upper_layers.py](upper_layers.py).

## Linking the layers

A mark $y$ has parameters $r_y,c_{jy},s_y$ as above. For a pair $A=\{y,y'\}$ use the [two-mark calculation](thirty.md#the-two-mark-price). Write $q_A$ for the number of fixed colors, $r_A$ for the total group size, $s_A$ for the number of edges removed with the group colors and $e_A=E-s_A$. A color with transversal pair $A$ is fixed. Otherwise merge the two crossing groups of that color by union. A fixed color has no ordinary edge. Thus
$$
 r_A\le r_y+r_{y'},\qquad
 \max(s_y,s_{y'})\le s_A\le s_y+s_{y'} .
$$
The sum over pairs of $s_y+s_{y'}-s_A$ is exactly $\sum_{O_{tk}}\binom k2(t-k)$. Only an ordinary star can have ordinary edges and supply groups at both marks.

In the pair minimum use deficit price one and excess price zero. Use [both deficit bounds](pair-overlap.md#pricing-the-two-bounds), replacing the degree ceiling $6u+\mathrm{cap}$ on any $u$ vertices by $4u+X$, using the upper endpoint for $X$. This is the only use of that ceiling. The price on $r_A$ must be at least fifteen times the discount rate. Keep the truncation at $r_A=m$ and the full range of $e_A$ there. In the other bins use $(a-4r_A)_+\le e_A\le b'$ on an edge interval $[a,b']$. Use the class totals for $q_A,r_A,e_A$ and the [discount sum](pair-overlap.md#several-hits-of-one-color) as before. In the code these prices are named **q**, **r**, **other**, **disc**. We next give the extra inequalities supporting all other terms.

### Sums of upper and lower tails

An expression below bounded by a sum of unit terms and color terms can be added at any nonnegative price in the pair minimum. Add the matching unit terms to the unit rebates and the color terms to the class bills. Write $\langle x\rangle=x_+$.

* **up** at $j$ uses $2\langle r_A-j\rangle$, paid by $(z-1)\langle 2r_y-j\rangle$ at each mark, by the upper bound on $r_A$.
* **su** at $j$ uses $\langle s_A-2j\rangle$ paid by $(z-1)\langle s_y-j\rangle$. **sl** uses $\langle 2j-s_A\rangle$ paid by $(z-1)\langle j-s_y\rangle$ and the ordinary-star correction $\binom k2(t-k)$. **sb** uses $2\langle j-s_A\rangle$ paid by $(z-1)\langle j-s_y\rangle$ alone.
* **oddp** counts pairs where $s_A$ is odd. Each such pair must remove at least one color with an odd number of ordinary edges. A star at an ordinary point or a triangle with $k$ marks is removed on $\binom z2-\binom{z-k}2$ pairs if it has ordinary edges.
* **lt** at $(j,w,l)$ uses $2\langle 2(j-r_A)-l s_A\rangle$. At a unit use
$$
 (z-1)\left\langle 2\big(j-c_{1y}-w(2c_{2y}+3c_{3y})-8c_{4y}\big)-l s_y\right\rangle.
$$
Here $w=0,1,2$ and $l=0,1$. The weighted single lists at the two endpoints together count at most $2r_A$ plus the weight of the entries suppressed by fixed colors. A shared ordinary star has weight one at both ends, and a larger group occurs at just one end. Also $s_y+s_{y'}\le2s_A$. Thus for **lt** add twice the suppressed weights to the class bill. At $M_{tk}$ this is $2k(t-k)$ multiplied by $w$ if $t-k>1$. The only other contribution is four from $D_2$.

For a lower bound in the pair minimum take $\max(0,a-e_A)$ for $s_A$ in increasing terms and $b'-e_A$ in decreasing terms. Drop the parity term unless $a=b'$. All terms using $r_A$ decrease or stay unchanged after truncation, since the lower tails vanish already at $m$.

### The price of a unit list

Maximize the group prices $\sum p_j c_j$ minus the ordinary edge levy times $s$, minus the waste bound and plus the preceding unit terms. As usual the group prices are deducted from the class bills and the levy on removed edges is added. Both may have either sign. A class giving $j$ groups of size $k$ with $e$ ordinary edges thus adds $j(e\cdot\mathrm{levy}-p_k)$. Use each actual $s$ from zero through $4c_1+c_2$. Extra trials beyond the edge interval can only increase the maximum.

For any upper bound on a sum of unit statistics by a sum of color costs one may also subtract the statistic in the rebate and add the cost in the class bill at a common nonnegative price. Use the [shared-crossing inequality](Shared-Crossings.md) as follows.

* **odd** counts lists where $s$ is odd. Pay once per group of each color with odd ordinary edge count.
* **pos** at $j=1,2,3$ uses $\langle s-jc_1-c_2\rangle$, paid by $\langle e-j\rangle$ per singleton group. An ordinary edge of a triangle supplying a group of size two is already allowed by $c_2$. **neg** uses $\langle jc_1-s\rangle$, paid by $\langle j-e\rangle$ per singleton.
* **nonhm** uses $\langle c_1-8\rangle$ paid by all non-HM singletons. Indeed there are at most four distinct ordinary HM exceptions through the mark. Only a pure one can repeat, and at most twice by [crossing multiplicity](thirtythree.md#zero-or-one-crossing-edge) and [exchange](thirtyfive.md#copies-of-one-exception). **singleton** uses $\langle c_1-4\rangle$ with the same payment plus five per second pure copy. At six marks the limit can instead be four plus one at all marks for a split, or four plus one just at the prescribed coincident pairs in the absence of a split. In these cases drop the five per copy. Count a coincident pair at each of the five positions in any same-center repeat, adding **dup** to the rebate there and deducting five times that price per such second copy.

At six marks [joint erasure](Rainbow-Joint.md) excludes $M_{40},M_{43}$. The [preferred choice](ordinary-paths.md#a-choice-at-six-marks) and the [four-column exclusion](Fourteen-Columns.md#the-marked-hm-branch-at-six-units-is-impossible-at-27) exclude $M_{44}$ and marked HM colors. There is [at most one repeated pure site](Facet-Overlap.md). Split into the cases of no split and a split. Choose two possible four-leaf centers in the first case by [unit columns](unit-columns.md#six-marks), and just the omitted mark in the second by [split traces](split-traces.md#result). These special units may additionally price all groups of sizes two and three. Deduct the corresponding prices only at $M_{42}, M_{41}$, respectively. In the split case charge a nonnegative **exists** in the class bill per second pure copy and add it once to the requirement. At seven and eight marks allow a group of size four only at $z-4$ special units by [erasure down to three marks](unit-columns.md#erasure-down-to-three-marks).

## Simultaneous bounds on HM copies

At seven marks separate absence or presence of a marked HM class. At eight marks separate at most four from at least five marked HM classes. Here and below a count of classes includes copies. Use the [order-27 HM ceilings](Unit-Blocks.md#revised-ceilings-at-27), including [the final two reductions](Unit-Blocks.md#eliminating-both-repetition-peaks-at-eight-units). The total HM ceilings in order of increasing number $k$ of marked centers are $13,14,15$ at seven marks and $12,14,15,16$ at eight. At six marks use 13 from [the four-column test](Fourteen-Columns.md).

### Two repeated marked centers

**If two marked HM centers repeat, there is at most one ordinary pure HM class.** In fact the following argument works with six to eight units at any order $n\ge15$ in a minimum-mass first failure. The two centers $x,y$ belong to different [blocks](marked-copies.md#blocks-and-multiplicities), with distinct exceptions $J,K$ omitting both centers. Write $a,b$ for their multiplicities, both at least two. Any pure exception meets both $J,K$ and avoids $x,y$ by [exchange with a repeat](Unit-Blocks.md#a-repeated-center-lowers-the-intersection-bound).

Suppose there are two ordinary pure classes. Neither pure exception equals $J$ or $K$. Otherwise its name belongs to the common palette of the corresponding block but cannot serve a second all-mark facet. Thus the multiplicity of each exception in the four groups is at most $\max(a,b)$, even if the pure exceptions agree. Form a five-set of $x,y$, their ordinary centers and enough further ordinary points to reach five. At orders with fewer than three ordinary points the assertion is not used. All $a+b+2$ classes miss this site, which needs three names. Delete the five points, all these classes and three other names paying there. The latter have no surviving members. Restore all exceptions in $\max(a,b)$ colors. Indeed they are pairwise meeting, so put at most one copy of each in each color. The net saving of $5+\min(a,b)$ pays for the five points and their two weights, contradicting the smaller-order formula. The same reasoning covers two copies at the same ordinary center.

### The finite list of bounds

The [block rules](marked-copies.md#blocks-and-multiplicities) give multiplicities at most three, at most one three, and sum at most three for any two centers in one block. Distinct blocks avoid one another's centers. At seven marks all centers use one block. At eight marks the only alternative consists of a singleton block of centers and a block with one or two centers. Indeed with three centers, three singleton blocks would have identical exceptions. Distinct blocks intersect in exactly four points. At least five marked HM classes therefore require two blocks. A marked HM class necessarily has all five leaves marked by [repair](repair.md#one-exception). For a four-leaf class this two-block configuration excludes $M_{43}$. Its center belongs to a block, at least one marked leaf belongs to that block, and all its transversal pairs would have to lie there by the [common palette property](Unit-Blocks.md#finding-a-block).

For each allowed distribution in [rosters](upper_prices.py) use the following simultaneous restrictions.

* Use the total HM ceiling for $k$, and the actual number of marked HM copies.
* For each marked pair count the marked HM copies forcing it. In a block with $j$ centers each center of multiplicity $a$ gives $6-j$ entries $a$, and each two centers one entry equal to the sum of their multiplicities. These pair lists are disjoint across blocks. Thus their sums of $\langle q-1\rangle,\langle q-2\rangle$ are lower bounds for the corresponding full sums. Call them $Q_2,Q_3$.
* Let $K$ count colors of type $O_{00},M_{tt},D_3$. Each block has a common palette of six such colors. With two blocks each marked HM copy in one lies outside the other palette. Hence $K$ is at least six plus the larger block multiplicity in this case. Use six with one block, zero with none.
* Use at most four primary pure copies and four second copies, by the [intersection bound](thirtyfive.md#four-distinct-intersecting-exceptions). With a repeated marked center use three of each by [the improved intersection bound](Unit-Blocks.md#a-repeated-center-lowers-the-intersection-bound). With three centers in two blocks there is no split pure site. A split site avoids every marked HM center by the same exchange argument. It would have to consist of the five noncenters, the exception in the singleton block. But an ordinary pure color serves only one marked five-set, impossible in a common palette. Thus there is at most one second copy by [the coincident-pair obstruction](Shared-Crossings.md). With two repeated centers use the preceding lemma.

Deduct prices for all HM colors, marked HM colors, all pure copies and second copies from the class bills. Add the price **block** per eligible color counted in $K$. Subtract the **two** and **three** prices times $\langle q_A-1\rangle,\langle q_A-2\rangle$ in the pair minima. Subtract from the requirement the maximum over the finite list of the four total deductions, less the lower bound on $K$ times **block** and less $Q_2,Q_3$ times their prices. This uses a single list entry for all these constraints. At six marks use the direct ceilings of thirteen HM classes, five pure classes and one second copy with both pair-repeat prices zero.

## The combined price and the certificate

Use [upper_prices.py](upper_prices.py) with [the integer verifier](check_upper.py). The following normalization describes the calculation before multiplication by the scale $S=10^6$.

Price each unforced membership at one. For the forced layers with $0,1,\ldots,5$ marks use $(0,1,0,y_3,y_4,y_5)$ with $0\le y_i\le1$. Start the lower bill with the demand at these prices, namely $2z\binom m4+\sum_{i=3}^5y_i(1+i)\binom zi\binom m{5-i}$. Add the ordinary independent five-set count, since each independent site needs an unforced payment. Subtract the unit rebate maxima and add the pair minima with multiplicities as above. This adds a lower bound on the forced waste at single marks, and on the unforced payments still needed at pairs, with all linear and combinatorial adjustments described above. On layers three through five the unforced price is at least the corresponding demand price.

The upper bill per class starts with the forced sites at their prices, plus its full unforced bound. Use the [capacity bounds](five.md#normalization-and-capacities) and, with at least three exceptions, use the [sharper counts](twentynine.md#exception-prices-on-two-grounds). For an $M_{40}$ distinguish [ordinary absence and presence](ordinary-paths.md#four-leaves-at-a-mark). In the latter case at least three exceptions are required. All classes pay their own terms arising in the preceding comparisons.

Here are the other entries in the calculation.

1. **Ordinary graph.** Use the [nonneighbor recursion](thirtyfour.md#a-recursion-on-nonneighbors) and the [three closing prices](ordinary-paths.md#triangles-by-number-of-marked-leaves). Let $P$ be the edge price, $t$ the triangle price, and use a convex combination of the degree bounds [fifth10](triangle_prices.py) with $5t\ge\sum_{u,v}(3u+(m-3)v)w_{uv}$. The closing prices lie in $[0,t]$. Use the upper and lower endpoints of each interval on $E,X,B$ with separate nonnegative prices, as in [the common ordinary graph](thirtyone.md#the-common-ordinary-graph). For $E$ add the lower price times the lower endpoint and subtract the upper price times the upper endpoint from demand. Add $P$ plus the difference of the lower and upper prices per ordinary edge to each class bill. For $X,B$ make the same endpoint adjustment in demand and subtract the corresponding price differences on the actual degree terms in the lower bound.

   Use any signed packing price $p_i$ on ordinary-centered stars with $i\ge2$ ordinary edges. Subtract it from the class bill and subtract the sum of those prices at each center in the graph lower bound. This uses the actual packing at the center. Add the price of (1) per unit of its left side to the graph lower bound and per unit of its right side to the class bills. Thus for each vertex minimize over degree $d$ and nonnegative pack counts $n_i$ with $p_v=\sum i n_i\le d$ the expression
$$
 \frac1{10}\sum_{u,v}w_{uv}\mathrm{fifth10}(m,d,u,v)
 +P d/2-\Delta_X(d-4)_+-\Delta_B(2-d)_+
 -\sum_i p_i n_i+\mathrm{capacity}\,(d-4-p_v)_+ .
$$
   Here $\Delta$ denotes the lower price minus the upper. Multiply this minimum by $m$ for the graph term. The price of triangles needed for the recursion is paid in the class bills. The representation as a maximum of linear forms in the code uses the **negative** of ten times the displayed minimum.
2. **Ordinary cycle.** Use [trace cases 0–4](thirtytwo.md#hiding-classes-on-a-cycle), with case 5 allowing all possibilities without that test. Use the [path comparison](ordinary-paths.md#two-paths) in every case. Deduct prices for the counted classes from upper bills and the respective caps times those prices from demand. The path price is on the comparison cleared of denominators.
3. **Primary copies.** As in [the majority comparison](thirtyfive.md#four-distinct-intersecting-exceptions), for $j=1,3,5$ deduct the number of $j$-subsets of marks on which a primary ordinary HM exception has a majority, at its price. Deduct $4\binom zj$ at that price from demand. The **mate** price adds to each primary pure bill and subtracts from each second copy. There are at least as many primaries.
4. **Deletion.** Use the [six types](twentynine.md#exception-prices-on-two-grounds) and the [maximum discount](deletion-prices.md#the-maximum-discount) simultaneously on the ordinary collection and on all typed classes. Use the total HM ceiling or $27-13+K$, whichever is smaller, for the one-loss ceiling with designated center weight $K$. At six marks use the ordinary collection plus every marked star with at least four leaves, $K=2$. Also take the ordinary collection with just one possible marked four-leaf center, $K=1$. With a split this one center suffices for all of them. Without a split sum the two choices, so the ordinary terms occur twice. For the common price convention the whole single-center calculation is doubled in the split case as well. At seven marks use the [extra collection](ORDER28.md#which-centers-can-be-deleted-together) with $K=3$ in the absence of a marked HM class, and $K=4$ otherwise, adding respectively just $M_{40}$ or all marked stars of at least four leaves. Subtract each collection's discounts from the applicable class bills and its maximum from demand.

Take the largest upper bill over all allowed class types and their possible roles. The required bill exceeds $b$ times that maximum. All prices except the specified free prices are nonnegative. In addition to the group, levy, edge and packing prices, the two-mark coefficients on $q_A$ and $e_A$ may have either sign since their class totals are exact.

### Replay

Run from this directory with NumPy installed.

~~~bash
leancap-run python3 -B check_upper.py
~~~

For the [combined replay](replay-order27.sh) run
```bash
leancap-run bash replay-order27.sh
```
with NumPy and `python-sat==1.9.dev27` available. This includes the order-27 profile and weight checks, the [two joint rainbow comparisons](Rainbow-Joint.md#erased-centers-on-21-ordinary-points) with propagation checks, and this integer verification. Run [five.py](five.py) for the joint order reduction.

The [certificate](upper27.txt) gives each row as $z$, second-case bit, trace case, lower and upper endpoints for $E$, then for $X$, then for $B$, then $\gamma$. The second-case bit indicates respectively a split at six, presence of marked HM classes at seven, or at least five marked HM copies at eight. The remaining fields are named integer prices with omitted prices zero. The unit price **one** is implicit. The verifier uses ten times the scaled bills to avoid division in the graph term. It bounds the magnitudes of the integer dot products before using 64-bit arithmetic. For interval coverage it uses $E\le 5b$, $0\le X\le 2E$ and
$$
 \max(0,2m-2E+X)\le B\le\min(2m,(4m-2E+X)/2).
$$
Both inequalities follow by summing degree contributions. These are necessary conditions, so every actual graph is included.

All 3,014 rows pass. The smallest margin is $47574/(10S)>0$, attained with eight marks, at most four marked HM classes, no cycle test, $E=43$, $25\le X\le26$, $0\le B\le4$ and $\gamma=0$. This finishes the contradiction for all three possible mark counts at order 27.

The [optional search](upper_search.py) uses HiGHS and SciPy. For example a single interval at six marks is

~~~bash
OPENBLAS_NUM_THREADS=1 leancap-run python3 -B upper_search.py 6,0,0,33,33,6,6,3,3,4
~~~

The floating calculation supplies candidate prices. The proof uses only the integer replay.
