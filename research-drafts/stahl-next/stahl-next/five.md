# Five-subsets, excess demand and deletions

## Theorems

For $n\ge10$ and every positive integer $q$,
$$\chi_{5q-3}(KG(n,5))=qn-6.$$
For all these orders the same uniform demand plus arbitrary nonnegative integer point weights costs exactly $qn-6$ plus their sum. Indeed complete all the point weights to their maximum by adding full stars, then apply the uniform result at the increased fold. This also gives every smaller residue $0,1,2$ by two-name descent.

There are no remaining tests for $r=3$. For $r=4$, [at most four marked points](four-marks.md#theorem) at base one cost exactly $n-8+W$ at every order and all weights. A first failure of the uniform formula therefore requires at least five distinct residual marked points. The corresponding interval of possible first failures shrinks from 12–79 to **15–36**, with the individual sufficient $Q$ in [five.txt](five.txt). The [shrinking-ground theorem](link.md#theorem) gives $Q\le6$ throughout. The [grouped-star bound](star-prices.md#result) lowers this to $Q\le5$ from order 23. Removing support four lowers the sufficient $Q$ to five at 14 and four at 36. [Two surplus centers](fourteen-centers.md#result) and [two successive restrictions](retained-fourteen.md#result) lower it further to three at 14. [Counting the unit centers](few-units.md#result) also bounds the mass at 14 by eight, with at most one double mark. [Assigning classes of size at least 517](unit-fourteen.md#result) excludes the double mark. [Assigning the unit marks or deleting their centers](fourteen.md#theorem) settles all weights at fourteen. [Three-center deletion](fifteen-weights.md#result) lowers the sufficient fold at fifteen to 16. [Removing a triple mark](triple-fifteen.md#result) lowers it to 11. The remaining tests are

| Orders | Sufficient fold | Predicted price |
|---|---:|---:|
| 15 | 11 | 37 |
| 16 through 22 | 26 | $6n-8$ |
| 23 through 35 | 21 | $5n-8$ |
| 36 | 16 | 136 |

This is a joint reduction. No unconditional price above an unresolved smaller order follows from the absence of a first failure there.

## Normalization and capacities

Take $d=5-r$ equal to 1 or 2. The standard upper bound copies the natural coloring and descends. A least failing order and then least $q$ gives the [star reduction](../stahl-four/Stahl-Four.tex) verbatim with five in place of four. More explicitly pad to $qn-2r-1$, remove $a_i$ star classes at each point and set $e_i=q-1-a_i$. Restriction away from $i$ shows $a_i<q$, and if all $a_i>0$ one full layer could be subtracted. The matching case $n=10$ is immediate, and $q=1$ follows by descent to the ordinary Kneser theorem. Thus with $W=\sum e_i$ we need
$$b=n+2d-11+W,\qquad \max e_i=q-1\ge1$$
nonstar intersecting classes supplying $d+e(S)$. At eleven points Erdős–Ko–Rado already excludes this. Conversely to exclude all $q\le Q$ at one order it suffices to exclude the saving at $Q$, by adding natural layers.

Enlarge classes to maximal intersecting families. Pair transversals force all their extensions and are mutually intersecting, forming a star with $t\le5$ edges or a triangle. A triangle forces exactly the sets containing at least two of its vertices. Write $A=\binom{n-1}4$, $L_n(t)=A-\binom{n-1-t}4$. The following are upper bounds on class sizes, verified in increasing order for the relevant integers by [five.py](five.py).
$$
\begin{aligned}
T_0&=A-\binom{n-5}4-\binom{n-6}4+\binom{n-10}4+\binom{n-7}2+3,\\
T_t&=A-2\binom{n-6}4+\binom{n-11+t}4+2 &&(1\le t\le4),\\
T_5&=A-\binom{n-6}4+1.
\end{aligned}
$$
Here $T_0$ is [Frankl–Wang, Theorem 1.9 and (1.5)](https://arxiv.org/pdf/2605.08603), and $T_5$ is Hilton–Milner. The triangle size $3\binom{n-3}3+\binom{n-3}2$ is at most $T_3$.

For a star with center $y$ put $N=n-1-t$ and $u=5-t$. Beyond $L_n(t)$ forced members, the sets through $y$ avoiding all leaves give a family $P$ of four-sets on the remaining $N$ points. Those missing $y$ contain all leaves and give a family $B$ of $u$-sets on those points. They cross-intersect and $B$ has empty intersection, else another leaf exists. If $u=1$ and $|B|=j\ge2$, the sum is at most $j+\binom{N-j}{4-j}$ (zero binomial for $j>4$), at most $2+\binom{N-2}2$. For $u\ge2$ and both nontrivial, apply [Frankl, Theorem 4.1](https://arxiv.org/pdf/2209.01826) with ranks $4,u$. This gives exactly $T_t-L_n(t)$. For $t=1$ a common point of $P$ would itself yield another pair with the leaf, and $P$ is nonempty by nontriviality of the original class. For $t=2$, empty $P$ forces a triangle. For $t=3$, empty $P$ costs at most $\binom Nu$. If $t=2,3$ and $P$ has a common point, separate the at most $\binom{N-1}{u-1}$ members of $B$ through that point. Apply Theorem 1.6 of the same paper at ranks $3,u$ to what remains and the link of $P$, giving a further $\binom{N-1}3-\binom{N-1-u}3+1$. The checker compares both bounds to the allowances.

The preliminary capacity test $bT_5\ge d\binom n5+WA$ is decreasing in $W$ after subtracting the demand. At $W=1$ its deficit has strictly positive forward differences through degree five starting at 32 for $d=2$, at 80 for $d=1$. At the earlier orders the surviving $b$ are at most 25 and 71 respectively.

## Forcing multiple classes outside Hilton–Milner

For $d=1$ require at least 4, 3, 2 classes outside HM as $b\le24$, $25\le b\le43$, $44\le b\le71$. For $d=2$ require at least 7 for $b\le20$, otherwise 6. At twelve points the preliminary test for $d=2$ already fails.

Indeed keep one fewer than the stated number, say $j$ arbitrary classes. Enlarge the remaining $H=b-j$ to HM families. The center multiplicities minus marks, sorted increasingly, sum to $n+2d-11-j$. On each ten-set their sum is at least $2d-j$ by 126 complementary pairs and $H<126$. The eleventh entry is therefore nonpositive. On the nonpositive initial segment the $j$ arbitrary classes must meet base demand plus the absolute differences, up to $H$ losses.

For $d=1,j=1$ the ten-set inequality is impossible. For $j=2$ the first eleven need ordinary coverage and $H\le41$ losses cannot hit all relabelings of the eleven-vertex Schrijver graph among 462 vertices. For $j=3$ use twelve points if the twelfth entry is nonpositive. A random Schrijver copy has 36 out of 792 vertices, tolerating 21 losses. Otherwise the first eleven sum to at most $-1$ and need $462+210>3\cdot210+21$.

For $d=2$ the same Schrijver argument applies since a double coloring descends to an ordinary coloring saving two names. For $j=5$ use twelve points with at most 20 losses if possible. Otherwise the first eleven need $924+210>5\cdot210+20$. For $j=6$ use thirteen nonpositive entries if possible ($91\cdot14<1287$). If the twelfth is positive, the first eleven need $924+420>6\cdot210+14$. In the remaining case the first twelve need one extra mark with at most 14 losses. Six nonstars can supply only $6\cdot316<1584+330-14$. A star at the mark leaves the ordinary double demand with five classes on twelve points. A star elsewhere leaves double demand with a mark and five classes on eleven. Both were just excluded.

## A general cycle lemma

To make a prescribed set unstable we need one edge inside it. Suppose a linear forest has no edge inside a prescribed $k$-set. If fewer than $2k-2$ forest edges cross the cut, an edge can be added inside the set. Indeed, with $a$ internal vertices there are $2a$ incident crossing edges. Failure requires at most one other vertex, or exactly two which are ends of the same path. In the latter case their two incident edges also cross.

If fewer than $2k-4$ edges cross, we can even require that the new edge avoid crossing one specified future cut. Split the $k$-set into the two sides. On either side of size $s>0$ failure requires at least $2s-2$ incident edges by the same argument. These charges are disjoint.

Consequently process prescriptions in increasing size. At zero-based step $i$ of size $k$, reserve $\max(0,i-2k+3)$ distinct earlier steps to avoid this cut. An earlier step of size $l$ and index $a$ is available once if $a<2l-4$. This schedule is computed before choosing edges. If a prescription is already met, skip its edge, which saves a crossing for any reservation. Complete the resulting paths to a cycle. One may first combine two prescriptions sharing a pair by prescribing just the pair. The routine **sg** uses pigeonhole on the sum of their pair counts, testing all possible sizes of the two combined sets, up to two combinations. A triple representing two exceptional five-sets may also be replaced by those two individual prescriptions. Fewer actual losses can always be padded.

## The double-demand recursion

The routine **check** excludes states by decreasing $b=n+W-7$. It allows $h$ isolated losses, $q'$ blocks of losses through a quadruple, up to $v$ blocks of at most four losses each through a quadruple, and $t'$ groups of at most two losses sharing a triple. Their total is bounded by $H=h+(n-4)q'+2t'+4v$. Subtract $H$ in the capacity test. Always try Erdős–Ko–Rado first. For $W=0$ use the cycle lemma (treating short blocks like full quadruples) or a random stable copy, with stable fraction $n\binom{n-5}5/((n-5)\binom n5)$. At twelve points with $H<69$, a star or a class of type 4 or 5 can be discarded by deleting its center. This leaves eleven points and at most $H+8<84$ losses, impossible by Erdős–Ko–Rado. The other five classes together have capacity at most $5\cdot303=1515<1584-H$ if all classes have type at most three.

A useful refinement of descent allows us to omit one isolated loss when choosing the cycle, or one entire triple group on at least twelve points. The two losses of a single group occur on distinct sets, so no vertex on the cycle loses both names. In general a double coloring with $b$ names and at most $b-3$ singleton lists gives an ordinary coloring on $b-2$ names. Reserve all singleton names and color every list meeting them by a reserved name it contains. At least three names remain, and the disjoint pairs on those names admit ordinary descent saving two. Here $b=n-7$, so the omission still contradicts Schrijver.

For positive weight, discard a star by consuming one mark at its center or deleting an unmarked center. Test both possibilities recursively before using nonstar bounds. Now count the classes of type 5, type 4 with $|B|\le4$, and type 4 with $|B|>4$ separately. Their capacities are $T_5,T_4,L_n(4)+n-5$ respectively, since in the last case $P$ is empty. Every other class costs at most $T_3$ in the capacity test. Enumerate all count triples whose total capacity reaches the adjusted demand $D$. The early skips in **check** use the most generous possible bound on the unspecified counts or a successful batch using only the specified counts.

### Batch deletion

From the three counts choose any subcounts $a,c,f$ with positive total, leaving $j=b-a-c-f\ge4$ classes. Subtract one full star for each chosen class, charging its exceptional sets to the losses. This changes the loss parameters to
$$(h+a,q'+f,t',v+c).$$
This is a relaxation even when multiple losses coincide. Require
$$h+a+6(q'+f)+2t'+4(v+c)<126.$$
This bounds the losses on **any ten points**, even when a full quadruple block has many more members globally.

Sort the center counts of the chosen stars minus the marks as $x_1\le\cdots\le x_n$. They sum to $n-7-j$. The remaining demand before losses is $2-x(S)$. Among the 126 complementary pairs on the first ten points some pair has no losses. The $j$ classes supply at most $j$ incidences there, so the first ten entries sum to at least $4-j$. Consequently $x_{11}\le0$, since otherwise the total would be at least $n-6-j$.

Take $m$ equal to the smaller of $j+7$ and the number of nonpositive entries. On the first $m$ points the marks $-x_i$ total at least $j+7-m$. This is immediate for $m=j+7$ and otherwise follows by subtracting the positive tail. Trim to exactly this weight. The $j$ arbitrary classes would witness a child state with order $m$, weight $j+7-m$ and the updated losses. Thus one choice of subcounts works if every child for $11\le m\le\min(n,j+7)$ is excluded. The recursion tries different choices for different count triples. In particular it can stop before deleting all exceptional classes if retaining some gives a better loss bound.

Finally when both high types are absent, discard a type 3 with $|B|=2$ if present, at cost one triple group, consuming a mark or deleting the center as for a star. Otherwise use the remaining capacity bounds below. Every call decreases the number of classes. The double-demand checker runs on **every** positive weight passing preliminary capacity, independently of the earlier lower bounds on classes outside HM. Its empty output table proves the theorem.

Here is the last size bound **weak** for type 3 with $|B|\ge3$. Regard $B$ as a graph on $N=n-4$ points. Empty $P$ was treated above and $\binom N2\le N+\binom{N-1}3-\binom{N-3}3$. A vertex of degree at least five is in every covering four-set, so use the common-point bound above. Otherwise $|B|\le16$ by a covering four-set. An intersecting graph must be a triangle, costing $3\binom{N-3}2+N$ including its three edges. Two disjoint edges leave $a=\binom N4-2\binom{N-2}4+\binom{N-4}4$ covering four-sets. A further edge joining them removes $\binom{N-4}2$ choices, disjoint removals for distinct joining edges. A further edge with one or two outside endpoints removes respectively $2\binom{N-5}2+N-5$ or $4\binom{N-6}2+4(N-6)+1$ by counting covers avoiding its endpoints. For three edges add three to $a$ minus the least removal. For four through thirteen add thirteen but count at least two removals if all further edges join the original edges. For fourteen through sixteen edges some two points of a covering four-set have degree four, since $4+3+3+3=13$. A cover missing a degree-four point must be its exact neighborhood. Hence at most $\binom{N-2}2+2$ covers exist. Even adding sixteen gives at most $N+\binom{N-1}3-\binom{N-3}3$ for $N\ge8$. This gives the implemented maximum.

## Single-demand certificates

The [price file](prices.txt) contains rows $n,W,z,x,y,p$. Take the $m=n-z$ unmarked points when $z$ is the support size. A row with $z=0$ instead uses all points and applies at every support. Put $D=\binom n5+WA$ and $Q=D-\binom m5$, setting $Q=0$ for the all-point test. Charge $x$ per required incidence and an additional $y$ for each meeting the support in the support test. Both are nonnegative and $x+y\le S=10^6$. Charge instead $S$ for one incidence on every independent five-set of the pair union on the chosen points, adding $S-x$ to its baseline.

For a class with $a$ projected pairs let $L,U$ count the forced members through a pair on all and on chosen points respectively. Use $L_n(t),L_m(a)$ for stars and exact counts for triangles. With capacity $C$ its bill including pair charges is at most
$$S(C-L)+xL+y(L-U)+pa.$$
Indeed the members outside all pairs of their class each cost at most $S$. Repeated pairs may be billed repeatedly. The required bill is at least
$$xD+yQ+\min_G\big((S-x)I_5(G)+p|E(G)|\big).$$
Here $G$ ranges over graphs on $m$ points. The [cloning argument](../stahl-four/pair-prices.tex) works at any uniformity. Moreover only **balanced** unions of cliques are needed. For two parts of fixed sum the objective is affine in their product. Among minimizers use the fewest parts. A nonnegative coefficient allows merging, so it must be negative and the two sizes differ by at most one. This proves the formula in **profile**. The checker requires a strictly positive deficit against the maximum bills respecting the HM count. All arithmetic is integral.

At twelve points remove all supports by the [diversity argument](twelve.md#theorem). At every order [one extra symbol on signed faces](three-marks.md#one-extra-symbol) removes support at most three. For four use [the graph on a common core](four-cores.md#theorem) and [comparison of the first columns](four-marks.md#a-triple-opposite-a-pair). The [small palette counts](three-marks.md#the-last-two-palette-bounds) run inside `five.py`. The [large-class reduction](large-thirteen.md#result) leaves six weight profiles at thirteen. The [collision of centers](thirteen.md#theorem) excludes all six. The [earlier local tests](neighborhoods.md) and [one-mark path check](one-mark.md#the-finite-check) still run as regressions. Independent proofs include [a cycle of four pairs](two-marks.md#four-pairs-with-a-unique-common-point) for support two, [swap chains](three-thirteen.md#theorem) for three marks at thirteen and [recording four names and exceptions](three-fourteen.md#theorem) at fourteen. Finally $q\le\min(6,W-z+2)$ on the surviving supports by [repair at a heaviest mark](heavy.md#repair-with-two-four-sets) and [pricing the original link](link.md#the-price-of-an-original-link) on a shrinking ground. [Nesting the exception lists](laminar.md#result) and charging forced excess separately on the marked layers removes weight five from order 25 on. [Retaining the star sizes](star-prices.md#result) also removes weight five at 23 and 24. At order 14 [the four-class matching bound](fourteen-centers.md#four-large-classes-on-one-matching) removes weight four and [two restrictions at the triple mark](retained-fourteen.md#result) remove weight three. [No surplus](no-surplus.md#theorem) and [the medium classes](unit-fourteen.md#result) remove weight two. [The last 27 rows](fourteen.md#assignments-and-deletions) then exclude all unit weights at fourteen. At fifteen [projected size charges](fifteen-weights.md#charges-after-deletion) remove weights four and five. [Two surplus points](surplus-fifteen.md#result), [the better first deletion](middle-fifteen.md#result) and [triples covering the exceptions](wide-fifteen.md#theorem) then [remove weight three](triple-fifteen.md#result). This uses [ten losses on every matching](ten-losses.md#theorem), checked separately with `leancap-run bash replay-ten-losses.sh`. The routine **verify** prints the corresponding sufficient thresholds, using $W+1$ for the double-demand recursion. The price calculation uses no solver or floating-point decisions. The separate local proofs at thirteen and fourteen replay solver-generated certificates with an independent checker. An unresolved branch is not a construction.

## Formalized part

[StahlBatch.batch](Batch.lean) proves the arithmetic of the batch step with arbitrary residue $r$ and base demand $d$, at rank $r+d$. Give the nonpositive surpluses first and the positive ones last. The proof only needs the complementary bound on the first $2(r+d)$ points. It constructs the trimmed marks with their pointwise bounds and exact sum. Specialize to $r=3,d=2$ here. This verification covers the reduction from the two numerical hypotheses, not the derivation of those hypotheses or the finite checker.

## Crossing pairs at one mark

At orders 41 and 42 a first residue-four failure cannot have just one unit of residual weight. The next section handles multiple marks. The routine **crossing_test** proves this refinement without using the HM count.

Write $m=n-1$, $b=n-8$. A pair star centered at the mark with at least two leaves is impossible. Removing its class leaves ordinary demand with exceptions containing a fixed pair of leaves. Make that pair consecutive and apply Schrijver on the stable sets. Thus among classes with a transversal pair through the mark, each has just one such pair or is a triangle. Choose one such pair per crossing class. Let $r$ count these classes.

For a marked set whose four other points contain $i$ chosen neighbors with multiplicity, at least $(i-2)_+$ forced incidences are wasted. The sum is minimized by distinct neighbors, giving
$$V=\sum_{i=3}^4(i-2)\binom ri\binom{m-r}{4-i}.$$
Indeed balancing two multiplicities decreases the sum by convexity after pairing four-sets exchanged by their transposition. If some neighbor repeats, the final balancing move takes $(2,0)$ to $(1,1)$ with all other positive counts one. It saves at least $(r-2)\binom{m-r}2$ by triples containing exactly one other chosen neighbor.

For distinct neighbors each noncrossing class with $a$ pairs wastes at least another $a\binom{\max(0,r-6)}2$ forced incidences. Choose a pair and two chosen neighbors outside all its pair vertices, of which there are at most six. The resulting sets are distinct within the class and already receive two crossing incidences.

Use the earlier price argument with scale 100, baseline zero and marked price $y$. The forced marked part of each bill loses $y$ times the extra noncrossing waste just proved. Add $yV$ and the repeated-neighbor correction when applicable to the required side. Maximize bills separately for the two groups, checking all $r$ and both multiplicity cases.

## Several simultaneous unit marks

The following extension eliminates **all** remaining first-failure profiles at 41 and 42. The price table and preliminary bounds leave only $W=z\le B$, with $B=5,4$ respectively. Keep each remaining class maximal on the original ground throughout.

Whenever a pair star with four or five leaves has a currently marked center, remove the class and consume that mark. The exceptions are supported through a quadruple and cost at most $n-5$ losses, since they avoid the center. With $z$ marks remaining we have at most $(B-z)(n-5)$ losses. At zero marks the forest test hides all $B$ quadruples from a stable copy. At one mark we can still forbid any pair star centered there with two or more leaves. After its removal the forest test hides one pair and $B-1$ quadruples. Thus the previous one-mark test applies with the stated loss allowance. Each loss discharges at most the full scale, even if some forced memberships now exceed the reduced demands.

For $z\ge2$ let $m=n-z$. Charge 10000 per independent unmarked five-set and $y$ per demanded incidence meeting the marks. Use price $p$ per unmarked transversal edge as before. The new discount is $u$ per transversal edge joining a mark to an unmarked point.

Fix one mark. On sets containing just that mark and four unmarked points, count all its crossing edges present, with multiplicity across classes. If there are $r$ crossing edges at this mark then the summed excess over two, clipped below at zero, is at least
$$V(r)=\binom r3(m-r)+2\binom r4\quad(0\le r\le m)$$
by the balancing argument above. For $r>m$ every four-set in a balanced distribution contains at least four occurrences. The bound continues linearly with slope $\binom{m-1}3$ by summing all occurrences. Since $u\le y\binom{m-1}3$, the maximum of $ur-yV(r)$ is achieved in the tested range. Charge this maximum back once per mark.

Several of those edges can belong to the same class. Deduct from the waste bound the number of duplicate occurrences within classes. For a star at a mark with $a$ unmarked leaves the correction is
$$a\binom{m-1}3-\binom m4+\binom{m-a}4.$$
For a triangle with one mark it is $\binom{m-2}2$. Otherwise it is zero, since a set with just one mark uses at most one crossing edge of the class. This correction suffices because clipping excess is 1-Lipschitz. Sets used at different marks are disjoint as collections, so the discounts add.

Thus **multi_crossing** takes the earlier bill with baseline zero, adds $y$ times the duplicate correction and subtracts $u$ times the crossing count. For each possible number of marked leaves it checks both center locations, excluding only the stripped cases. It uses the largest bill for every remaining class. **unit_cases** checks the resulting margins including the accumulated losses. The smallest net margin is 6779042 in scale 10000. For order 40 use [two stages of cloning](forty.md#two-stages-of-cloning) and the [common-neighborhood inequality](forty.md#the-second-incidence). At 39 [buying pairs](thirtynine.md#result) also covers classes without a transversal pair and charges the full class at the marked rate when two marks form a transversal pair. At 38 [pairs at both endpoints](thirtyeight.md#result) handle the remaining 18 profiles, allowing up to two extra mark units. At 37 [repeated traces](thirtyseven.md#result) and a pair charge at a double mark exclude 20 profiles. The final loop checks that the list of sufficient orders starts at 15 and ends at 36.
