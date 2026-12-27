# Nine units and a second restriction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A bound in all twelve orders

In a minimum-mass first failure on $16\le n\le27$ points with nine unit marks, the total number of maximal Hilton–Milner classes satisfies **$u\le n-10$**.

Use the [ten-unit notation](Ten-Units.md) and the [marked blocks](marked-copies.md). The number $k$ of assigned HM centers is at most four. Erasing to twelve points gives $U=u-k\le n-13$. Equality in the old bound $u=n-9$ thus requires $k=4$, $U=n-13$.

Run [nine_ceiling.py](nine_ceiling.py) with assertions enabled. It uses the same profile, cheap deletion, charge, sorted count and repetition checks as for ten units. In particular two unassigned HM classes cannot share a center in any surviving row. Thus no marked center has more than two copies, and all unassigned centers are distinct. Among the four assigned centers at most one is alone in its block, since its exception would be the five noncenters. All other blocks have at least two centers each. Each block contains at most one repeated center. Thus the number $h$ of repeated centers is zero, one or two.

Delete the ordinary HM centers first, then the repeated marked centers together with their companions. For zero or one repetition use no shrinkage penalty. With two, the partition of four centers is $2+2$ or $3+1$. Delete a repeated center from a larger block first. At least one surviving HM class loses a leaf at the first step and at least two at the second. Hence the three valid penalty lists are $(0),(0,0),(0,1,2)$.

The checks leave nothing through 25 and just three rows at each of 26 and 27. All have $h=1$, four small classes, none with two exceptions, and five further large classes. Here is the remaining room at thirteen after deleting $U$ points and $U+1$ colors, including the allowance of one loss for each deleted color.

| $d$ large three-leaf | $a$ large four-leaf | Assigned four-leaf | Room at 26 | Room at 27 |
|---|---|---|---|---|
| 1 | 4 | 4 | 2 | 3 |
| 0 | 5 | 4 or 5 | 12 | 13 |

A small class projected to thirteen costs at least 82, or at least 90 if it is no larger than a triangle there. Even two such triangle-sized restrictions would spend 16 more than budgeted. By the [projection theorem](projection.md#theorem), at least two small classes therefore have just three exceptions **on the original ground** at a suitable point. We need only one.

At thirteen the [extra charge](triple-mass.md#two-further-charges-under-restriction) is nine. In the first row all five large non-HM classes thus have just two exceptions. In the second row at most one four-leaf class is long, costing at most eight exceptions when restricted to twelve points, since its exceptions extend a fixed four-set.

Restart from the original cover. Select all $u$ HM classes, all five further large classes, and one of the cheap small classes. This is $n-3$ colors. Use the following deletion rule, which also works for arbitrary weights.

**Keep the residual weights.** Given $n-12+W$ selected classes with specified centers, assign up to the weight at each center, taking as many as possible there. Erase those $b'$ assignments and their weight units. Every remaining selected center now has weight zero. Choose $n-12$ of the remaining selected classes, delete their centers and pad by zero-weight points to delete exactly $n-12$ points. There are enough such points since there are at most twelve marks. Keep all other classes. On the twelve points the remaining $3+W-b'$ classes face residual weight $W-b'$. Each deleted through-center membership either disappears from the ground or is covered by the weight reduction. Only exceptions of removed classes can cost losses. This is the [weighted matching theorem](ten-losses.md#theorem) setting, even if not all weights have been erased.

For our selected classes the total loss is at most
$$
 u+10+6+3\le37
$$
incidences. This contradicts the [42-loss minimum](ten-losses.md#theorem). The same three-exception class identified at thirteen is what makes the second deletion possible.

## Coupling different layers

For any collection of unit pairs $ij$, let $r_i$ be the total crossing list length and $r_{ij}$ the group total after removing fixed colors and uniting groups by color. Then $r_{ij}\le r_i+r_j$. For arbitrary real thresholds $a_i$ and nonnegative weights $w_{ij}$,
$$
\sum_{ij} w_{ij}(r_{ij}-a_i-a_j)_+
\le \sum_i \left(\sum_{j:ij}w_{ij}\right)(r_i-a_i)_+ .
$$
This follows termwise and remains true on truncating the pair lengths from above. It works at all orders. In particular one can price every integer threshold simultaneously. This enforces a necessary condition on the lists chosen by separate local minima. It complements the [within-list deletion obstruction](Shared-Crossings.md).

## Order 27 with nine units is impossible

Use the [order-28 ledger](ORDER28.md) at $n=27$, $m=18$, $b=27$, nine units, unrestricted trace case 5, class case zero. The six- and seven-mark special exclusions are inactive. The pair cutoff at eighteen was already checked there. Use the proved upper bound 17 in the HM debit, retaining seven as the [marked-copy bound](marked-copies.md). No change to the weaker deletion discount ceilings is necessary.

Each [integer row](nine27.txt) starts with inclusive bounds on $E,X$, then one signed integer $p$, eight nonnegative prices for the preceding coupling at thresholds one through eight, then the order-28 price vector. Each threshold $j$ adds its price times $(r-2j)_+$ at a pair and eight times its price times $(r-j)_+$ to a unit rebate. The latter slope is included in the prefix truncation test. Omitting nonnegative pair terms when the old pair charges all vanish is harmless.

Let $N$ count classes without transversal pairs. Price $p$ adds $p$ to each such bill and $\max(0,p)$ to the requirement. Indeed $pN\ge\max(0,p)$ for positive prices on the branch $N\ge1$, and for negative prices on the branch $N=0$. Zero works on both. This is a simultaneous integrality condition on the same cover that realizes the two layers.

Run `python3 -B check_nine27.py` from this directory with the [baseline dependencies](ORDER28.md#certificate-and-replay). It includes the ceiling replay. Since $E\le135$ and $X\le(2E-6)_+$ by summing degrees, the two branches over this integer region suffice. All 139 rows are strictly positive, with least numerator 323977 at scale one million. This excludes a first failure with this weighting. It does not assert the uniform formula at 27 independently of the smaller orders.

## One double among seven or eight marks

For $z=7,8$ with one double in the same twelve orders, **$u\le n+z-19$**. Indeed at most $k=z-5$ marked centers are available by [the marked-center results](marked-copies.md). They are units. Only equality $u=n-13+k$ in the old bound needs checking, when all $k$ must be used.

Run [double_ceiling.py](double_ceiling.py). The same profile tests apply with $W=z+1$. Use the [repetition test](mass-ten.md#how-many-classes-lose-a-point) before counting marked blocks. In particular no two unassigned classes share a center in the remaining rows. Two distinct singleton blocks are impossible since each would have exactly the same five noncenters as its exception. Exchange any unit of that exception for one center and the other name would disappear. Thus with seven marks the two centers share a block. With eight marks either all three agree or the partition is $2+1$. At most one center per block repeats, and the other centers in that block each lose a leaf on its deletion. For seven marks the penalty lists are $(0),(0,1)$. For eight use $(0),(0,0),(0,1,1)$, deleting a repeat in a nonsingleton block first when there are two repeats. No row survives. The double causes no padding issue since no assigned or unassigned HM class can be centered there, and the number of ordinary points is at least $n-8$.

### Seven units and a double at order 27

Use $m=19,b=27,u\le16$. [The table](eight_double27.txt) starts each row with a trace index, the inclusive edge bounds and the signed no-pair price defined above. The remaining fields are the usual order-28 prices. Trace index five means no trace restriction. Otherwise use the five cases of [the cycle argument](thirtytwo.md#hiding-classes-on-a-cycle). All rows cover the full degree excess interval. No unit-pair price is used with a double.

Run [check_eight_double27.py](check_eight_double27.py). It checks the eight-mark ceiling first, then both no-pair branches, all five trace cases and every edge count from zero to 135. The 29 rows have minimum numerator 5143030. This excludes the entire pattern.

### Six units and one double at order 27

Here $m=20,b=26$. When a marked HM center exists use $u\le15$ as above. In its absence we can strengthen this to **$u\le12$**. Run [the short check](no_marked_seven.py). At most six large four-leaf classes can be assigned, since their centers must be units. Apply the profile test with $k=0$, and delete all unassigned HM centers, padding with ordinary points. At $u\ge13$ only two rows survive, both with $u=13,f=6,j-c=4$. The restriction to fourteen has room less than the extra charge for even one long large class. Hence the other large classes have two exceptions each. Of the four small classes not already known to have two exceptions, at least one projects above triangle size, since otherwise the additional charge is at least $4(165-157)=32$. It has three original exceptions by projection. Restart, selecting all large classes, the $c$ two-exception small classes and this one. These are $26-3=23$ classes. Use the residual-weight deletion rule above, since $23=27-12+8$. The loss is at most $13+2(a+d+c)+3=34$, contradicting the weighted 42-loss theorem.

For the price argument use the two seven-mark branches from [the order-28 ledger](ORDER28.md), with extra deletion caps $14$ and $16$ in place of $15$ and $17$ because $n-13=14$. With a double, the old group price takes the cheaper of putting a group at the double and putting it at another unit. Among ordinary HM classes with at least one ordinary leaf, **at most four can put a group at the double**. Their exceptions would all contain that point, are distinct by ordinary edge simplicity, and hence satisfy the [four-exception bound](thirtyfive.md#four-distinct-intersecting-exceptions). Add $w$ to the deduction in that alternative and subtract $4w$ from the requirement. The other alternative stays available for every class. The estimate applies to every order considered here.

Each [row](seven_double27.txt) starts with the marked-HM branch (1 absent, 2 present), trace case, edge endpoints, no-pair count bin $N$, signed no-pair price, nonnegative $w$ and signed pure-copy price. The remaining integers are the standard prices. Bins zero through two are exact, bin three means at least three and permits only a nonnegative price. Add the bin times its price to the requirement. A positive pure-copy price applies at six or more copies and a negative one at five or fewer. Add the price per pure class and the corresponding endpoint times its price to the requirement. Zero covers either side.

[Replay](check_seven_double27.py) checks both marked-HM branches, all five trace cases, all four integral bins, both sides of the pure-copy split and every edge count up to 130. All 230 rows pass, with minimum numerator 6438544.

## A common palette and the ordinary cycle

Let $P$ be the number of ordinary-centered HM colors with purely marked exception, counting copies. At $6\le z\le9$ and $d\le1$ at most four distinct such exceptions occur since they pairwise intersect. Choose a five-set of marks containing the double if present, avoiding those exceptions. This is possible even at six marks because there are at least five choices. Its $6+d$ names are disjoint from the $P$ names. All these colors miss every ordinary site. Thus when $m=n-z\ge10$, the **actual** number $A$ of colors absent on ordinary sites satisfies
$$
 6+d+P\le A\le 2z+d-1,\qquad P\le2z-7 .
$$
The upper bound follows on any ordinary cycle by Schrijver. In particular throughout orders 16–27 with six marks, $P\le5$ and three splits are impossible. Two splits force $A\ge\sigma-1$ where $\sigma=2z+d-1$.

Use the [cycle lemma](thirtytwo.md#hiding-classes-on-a-cycle) with this actual $A$, omitting absent classes from all trace lists. With six marks the slack is at most $5-P$. With two splits only trace case zero is needed, since the slack is at most one and any two traces can be hidden. Otherwise only cases zero through three are needed, and in trace case $l$ the pure count is at most $5-\mathrm{OFFSET}[l]$, with offsets $0,2,4,5$.

For clarity, the ledger can use the old sufficient indicators with this choice of cases. A truly absent color can pay the full inactive deduction. In case zero each listed trace already gets just this deduction. In case one only triples and quadruples also get it. In case two the triple price is at most the inactive price, checked separately in the replay. A four-ordinary-leaf class in that case must be absent, so its absent bill is used. In case three the sum of inactive and quadruple prices applies to an absent class, and a present quadruple need pay only the latter. The path bound uses always-absent classes, and the $O_{53}$ paths have ordinary members. Thus no trace need be counted twice.

## Five units and one double at 27

Take the [preferred saving](ordinary-paths.md#a-choice-at-six-marks). The [profile replay](six_ceiling.py) bounds $u$ by 13 without a marked HM center and by 14 with one. Here $k=0,1$ respectively. Use $f\le2-k$ by [unit columns](unit-columns.md) and the absence of $M_{44}$ in the first branch, and by [moving the center](moving-hm.md) in the second. Only $u=14+k$ needs exclusion. In the first branch no such row survives. In the second, as in the nine-unit argument, repeated unassigned centers are impossible. Use the penalty list $(0)$ or $(0,0)$ according as the marked center is single or repeated. The survivors have $j-c=4$ and room less than 18 at thirteen. Thus one of those four projects above triangle size, giving three original exceptions. At most one extra charge unit occurs, so at worst one four-leaf class costs eight instead of two, or one three-leaf class costs three instead of two. The weighted deletion rule gives at most $15+2(a+d+c)+6+3=36$ losses. The replay also checks that when $u=14,k=1$ two unassigned centers cannot coincide, so the marked center has at most two copies then.

### Exclusion without a marked HM center

Keep $M_{40}$ and $M_{43}$ wherever the older six-mark restrictions allow them. The erasures using 22 ordinary points are unavailable. Use cases 3, 4 and 5 of [the earlier partition](thirtytwo.md#six-marks). The palette bound eliminates case 6. Two further prices enforce coexistence.

* At most one same-center second copy can occur, by [the matching obstruction](Shared-Crossings.md). Two distinct five-mark exceptions meet in at least four marks, hence have a common unit. Deduct the extra price from each nonsplit second copy and once from the requirement.
* Let $D$ count ordinary-centered nonpure HM classes whose exception contains the double, and $T$ the number of distinct pure exceptions. Then $D\le4$ and **$D+T\le5$**. At most one pure exception misses the double. All the other exceptions in this count meet at the double. In the seven-mark skipped-group calculation charge the sum of the two prices in the double alternative and the second price also on each primary pure class. Debit four and five times the respective prices.

The [82 rows](six_no_hm27.txt) start with exception case, trace case, edge endpoints, no-pair bin (minus one for unrestricted), signed no-pair price, double price, same-center price and joint double price. [Replay](check_six_no_hm27.py) checks every applicable branch and edge count through 125. The minimum numerator is 1020973. Thus a saving for this pattern requires the preferred branch with a marked HM center.

### Exclusion with a marked HM center

If a marked HM center exists its exception is the other five marks. All five facets omitting a unit have the same seven names. The facet omitting the double has at least six of those names by exchange and tightness at the HM exception. Consequently at least six colors meet **every** facet and all their members contain at least two marks. None can have a transversal pair involving an ordinary point, since maximality would give a member with at most one mark. Moreover any marked star with both marked and ordinary leaves serves a facet omitting a unit and cannot be one of those six. There is room for at most one such color. 

Designate six common names as the core. In the ledger they can only be no-pair classes, marked stars with all leaves marked, or all-marked triangles. Conversely every marked star with a marked leaf and every all-marked triangle serves a facet omitting a unit, by taking a facet containing a forced pair. Hence among those classes at most one is undesignated.

### Capacity on the upper layers

For $6\le z\le8$ and $m=n-z\ge z$, any intersecting class has at most
$$
 B=\binom{z-1}2\binom m2+\binom z4 m+\binom z5
$$
members containing at least three marks. Place the marks in random cyclic order and independently place a uniform ordered sample of $z$ ordinary points on the same positions. At each position start a triple of consecutive marks and a pair of consecutive ordinary points. Disjoint triple arcs give disjoint five-sets. At most three starts are possible in the class. Indeed after rotating one to zero the others lie in $\{-2,-1,1,2\}$ and each of $(-2,1),(-1,2)$ contributes at most one. Each sampled set is uniform on the three-mark layer. Take expectations and add the entire two higher layers.

For the double branch $B=2421$. Write $F$ for the forced count on these upper layers and $R$ for the unforced capacity after the exception bound. At scale $S$ the unforced bill of a designated class is at most
$$
 RS-\max(0,R+F-2421)(S-y_2).
$$
Indeed every remaining site below those layers has exactly two marks, with price $y_2$ and no extra surcharge in this branch. The bound increases weakly with the number of sites. A designated no-pair class pays the full inactive deduction including the path and applicable joint quadruple terms, and loses the ordinary removal allowance since it has no ordinary members.

Add the core price to each designated bill and six times it to the requirement. Subtract the stray price from each undesignated marked star with a marked leaf or all-marked triangle and once from the requirement. Both prices are nonnegative. For HM price $p$ and marked-copy discount $v$ the total discount is at most $14p+2v+\max(0,v-p)$ by the copy bounds above. Coordinate 98 prices the lower bound of one marked HM. As in the seven-mark calculation at most four ordinary-centered nonpure HM exceptions contain the double.

The [twelve rows](six_core27.txt) prefix the standard vector with case 2, trace index, inclusive edge endpoints, unrestricted no-pair placeholders $-1,0$, double price, marked-copy discount, core and stray prices. [Replay](check_six_core27.py) covers traces zero through three and edges 0 through 125 with minimum numerator **125992555**. Together with the preceding 82 rows this excludes five units and a double at 27.

### A common incidence constraint

For the other patterns the core need not be given in advance. Count incidences with all purely marked sites. Among the $A-P$ absent colors other than pure copies, let $R$ have no one-mark member. A color with a one-mark member can only serve purely marked sites containing that mark. Therefore
$$
 R\binom{z-1}5\ \ge\
 6\binom z5+d\binom{z-1}4-P-(A-P)\binom{z-1}4 .
$$
Here $d$ counts doubles. Pure copies serve just one such site each and any color serving such a site is absent on ordinary sites. More precisely a color realizing $t$ distinct sole marks serves at most $\binom{z-t}{5-t}$ sites, zero for $t>5$. Each of the $R$ colors obeys the upper-layer bound above. When pricing two-mark sites in unit cases one must also allow any applicable pair surcharge.

### Four profile checks

[Replay](four_profiles27.py) gives these upper bounds on $u$ before applying the final price exclusions. A star means equality requires a repeated marked center. The six-mark rows use the preferred choice.

| Marks | $k=0$ | $k=1$ | $k=2$ | $k=3$ |
|---|---:|---:|---:|---:|
| Six units | 14 | 15 | | |
| Five units and a double | 13 | 14 | | |
| Seven units | 13 | 15* | 15 | |
| Eight units | 13 | 14 | 16* | 17* |

Use the same candidate tests as above, retaining all rows with $u\ge11+k$ for further checking. Use $f+k\le2$ at six marks as above and $f+k\le4$ at seven with a marked HM by [one center](seven-three.md) (allow the outside mark too) or [two centers](seven-centers.md). Otherwise use $f+k\le z$. Keep any possible repetition among unassigned centers without further tests. In the distinct case use the marked blocks as before. With five noncenters there is at most one singleton block. Thus two centers then share a block and deleting one repeated center shrinks the other. For three centers with two repetitions start in a nonsingleton block, so at least one shrinkage persists through both steps. With six noncenters allow two singleton blocks and ignore shrinkage.

At $m=27-U$ between 13 and 15 let $L$ be the remaining room and $q=j-c$. At least
$$
 q-\left\lfloor L/\left(\binom{m-1}4-K_m-\mathrm{nonpair}(m)\right)\right\rfloor
$$
of these small classes project above triangle size $K_m$, hence have three original exceptions by [projection](projection.md). If this supplies $s=\max(0,q-3)$ classes, take them and all classes outside the $q$, dropping surplus selections to leave all but three colors. When $\delta=\lfloor L/\mathrm{long\_gap}(m)\rfloor\le1$, the extra charge argument above bounds losses by $u+2(d+a+c)+6\delta+3s$ with $d$ now the three-leaf profile count. Reject only if this is below 42 by weighted deletion. The surviving profiles are necessary conditions only.
