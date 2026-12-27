# Completing the matching before paying for the centers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Independent audit of the order-sixteen exclusion at mass nine, with a further restriction at five and six units

## Results and scope

Both mass-nine profiles are excluded. There is a counterexample to the greedy selection rule in the [original proof](https://github.com/Jason1649/Math/commit/6a43daa1d45102c9cd47db41d41ade176ecf95ed) and the [verification snapshot](https://github.com/Jason1649/Math/commit/93372ed7f49e30bd243d328c50c842be91cf03fe). The [subsequent repair](https://github.com/Jason1649/Math/commit/9810dd2bfcb1dd6e0689c611f4896e7c5c59ce87) changes the order of selection. The [earlier independent audit](trace-audit/Trace-Audit.tex) and [matching before payment](Opposite-Repairs.md#matching-before-payment) give another solution. Here a uniform completion argument removes **all matching-pool searches from the three-trace lemma itself**, even for a pair meeting a triple.

There is also a new restriction on the remaining cases. Write $j$ for the number of classes of size at most 936 and $r$ for the number of unreserved large classes. In a minimum-mass first failure at sixteen with $r=3$,

* at five units $j\le7$. Equality requires two different marked excess centers and one ordinary excess center.
* at six units $j\le6$.

The selection theorem behind these bounds works for unit weights with any number of unpaid points. It counts all eligible classes simultaneously. The other values of $r$ require separate work.

All results concern the marked reduction. I take the [first-failure normalization](heavy.md#theorem), [weight and center bounds](one-double.md), [ten-loss theorem](ten-losses.md#theorem), [large-family descriptions](heavy.md#two-four-sets-suffice-above-triangle-size), and the cited projection, size and rank-four lemmas as inputs. I have not certified the entire reduction from Stahl's conjecture. Run `python3 -B trace_completion.py` for the [independent finite checks](trace_completion.py), which use only the standard library.

## Counting the positive restrictions

Let $7+W$ intersecting families of five-sets of $V$, $|V|=16$, cover each $S$ at least $1+e(S)$ times, with nonnegative integer weights summing to $W$. Write $Y=V\setminus X$ for $|X|=4$, $h=e(X)$, $w=e(Y)$. Suppose $3+w+p$ restrictions to $Y$ are nonempty. A matching retains a set if it contains no matched edge. By ten losses $p\ge1$, and **any** $p$ positive restrictions together retain at least ten entries on every perfect matching of $Y$. Indeed drop these and all empty restrictions. This observation also justifies exchanging any retained empty class for any removed positive one.

For positive restrictions of size $f_i$ and common intersection size $t_i$, summing demand on $Y$ and on the twelve opposite sites $X+y$ gives
$$
 \sum_i(330-f_i)\le198+330p,\qquad \sum_i(t_i-1)\ge11p-39.
$$
Here cores are common intersections, and a class with no restriction on $Y$ is called absent. The first uses $\binom{12}5=792$ and star size 330. The second uses the $4+h-p$ absent classes at most twelve times each, and each other class at most $t_i$ times. The costs for $t=2,3,4,5$ are at least $210,294,322,329$ respectively. All other costs are nonnegative by Erdős–Ko–Rado. At $p=6$ the cleared gap is $329\cdot27-4\cdot2178=171$ and grows by $11\cdot329-4\cdot330$ per step.

For completeness here is the shorter [core argument](Lower-Cores.md#opposite-sites-and-common-points) at five. Each $y$ belongs to at least $2+e_y$ cores. If all cores were nonempty, assign each to one of its points and enlarge to stars. Assignment counts minus weights sum to eight and the five smallest sum to at least one. Thus the fifth is at least one, and all entries from the fifth on equal one. Yet all cores containing a fixed $y$ can be assigned to it, giving at least two. Consequently the cores of size at least two have total $\sum(t-1)\ge17$ and cost at most 1848.

There are at most eight such cores. Listing nondecreasing tuples over $2,3,4,5$ leaves 17. Their five largest entries dominate one of $24555,33555,34455,44445$ coordinatewise. Shrink to these sizes. In each of the first three cases hit the first two traces by equal or disjoint matching edges. The others leave at most six retained sites, since a four-set has at most four retained extensions. In the last case even five four-sets have at most 40 extensions, with retention probability $8/33$ each. This contradicts ten losses, proving $p\le4$.

## A uniform completion lemma

A proposed removal of $4+h$ classes is impossible under the following conditions on $Y$.

* Each ordinary list has at most four entries, or lies among the extensions of a four-set with at most one outlier. Call the latter a pencil.
* There are at most three further lists. Each is through a pair P, or through a triple T with at most two outliers. Their live traces admit a simultaneous hit by matching edges.

Destroyed traces leave just the outliers and count as ordinary lists. Exchange away retained empties. This leaves at most four positive lists and preserves simultaneous hittability. Fill empty slots with empty ordinary lists.

Fix $e$ distinct disjoint witnessing edges and complete uniformly. A set containing an edge is killed. For a set with $k$ free points that avoids those edges the retention probability is
$$
 \frac{2^k\binom{6-e}k}{\binom{12-2e}k}.
$$
This follows by symmetry on the free points. Taking maxima gives the following probabilities.

| Fixed edges | Five-set | Four-set |
|---:|---:|---:|
| 0 | 8/33 | 16/33 |
| 1 | 8/21 | 2/3 |
| 2 | 4/7 | 6/7 |
| 3 | 4/5 | 1 |

With $s$ live traces, $b$ of them triples, and $q$ ordinary pencils, charge $2b+4(4-s)-3q$ individual entries and four times each retained pencil base. Use $e\le s$. For $s=0$ simply count at most 36 entries. There is one refinement when $s=b=e=q=2$.

Distinguish one pencil base $Q$. If the two triples share an edge use it alone. Otherwise, if $Q$ meets either triple twice, hit that triple inside $Q$ and then hit the other off this edge. In the remaining case each triple meets $Q$ at most once. Hit the first avoiding $Q$, and the second avoiding the first edge. At least three points of $Q$ remain free, so its retention probability is at most $4/7$. The total is at most $6(4/7)+4(4/7+6/7)=64/7$.

Maximizing over the displayed choices gives the four upper bounds
$$
          96/11,\quad 208/21,\quad 64/7,\quad 48/5
$$
in order $s=0,1,2,3$. All are strictly below ten. This proves the lemma for multisets, without any independence assumptions between entries. For example, in the three-trace case there are at most seven outliers beside one base, or ten individual sites with no base. The worst bound is $4+7(4/5)=48/5$. The checker additionally tests every labelled second and third triple on nine points after fixing the first (7,056 tests), and every labelled second triple and distinguished pencil on twelve (108,900 tests).

## The order of selection

The old rule attempts to process a flexible triangle last. For triangle $012$ and fixed triples $034,156$, with the other deleted centers outside their union, centering at zero leaves $12$ meeting $156$, centering at one leaves $02$ meeting $034$, and centering at two leaves both conflicts. Thus the generator requiring disjointness of every pair from every other trace did not cover the conclusion of the rule. This is a counterexample to that implication only. The matching $12,03,56$ works.

Reserve large classes up to the weight at their assigned point, HM first. Write $d_x$ for the remaining debt, $b=\sum d_x$, and $r=7-j+b$ for the number of excess large classes. At their centers $d_x=0$. Every large list after deletion of its center has the ordinary description by the [tail bound](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders). Four excesses and the reservations at their centers are therefore impossible by the zero-trace case. In our applications there are at least four ordinary points for padding.

For $4\le j\le6$ put $q=4-r$. On a projection deleting any subset of excess centers suppose $j-3=q+b$ small classes admit P or T. For P the defining triangle means every member uses at least two of its vertices. For T there is a fixed center with at most two exceptions to the triple prescription off that center.

Record the entire triangle or the fixed triple. Any three such triples have a simultaneous matching. A shared pair hits two, leaving two free points in an unhit third. In its absence the unions of one, two and three triples have sizes at least three, five and six, so Hall gives two representatives each. Orient triangles opposite their witnessing edges. Every surviving pair is now a witness, and every surviving triple contains one.

If $a_x$ counts the resulting centers, then $\sum_x(a_x-d_x)_+\ge q$. Allocate exactly $q$ integer units within these capacities. At each used point take the allocated number of choices plus $d_x$ further choices there. This costs at most $q$ points. Include all $r$ excess centers and pad to four with ordinary points. For $D=\sum_{x\in X}d_x$ the number removed is
$$
                 r+(h-D)+(q+D)=4+h.
$$
No unpaid point enters by padding or excess. Coincident centers and two units at the same point cause no additional cost. A witness edge lost to deletion belongs only to traces that have themselves vanished. All other witness edges still lie on $Y$. The completion lemma now applies. The same payment works with arbitrary short lists when a direct size bound suffices.

## Recomputing mass nine

Here is an independent budget route around the earlier five-list case distinctions. At $W=9$ let $k\le4$ count marked HM centers, all units, and $U\le r$ the number of surplus HM classes, so $u=k+U$. Use the [marked blocks](marked-copies.md#blocks-and-multiplicities) and the following lower charges from [projection](projection.md#theorem) and [large classes](Lower-Five.md#charging-subsets-of-the-three-centers). A charge is star size minus actual size.

| Points | Small $J$ | HM $H$ | Other large $B$ |
|---:|---:|---:|---:|
|16|429|209|292|
|15|270|125|180|
|14|157|69|103|
|13|82|34|53|

Two excess HM classes cannot share a center. Delete that center with the two classes and any reserved HM companion. Allowing a companion only increases room. Even at $j=4,u=7$ the room is at most $5(1001)-3003+3-4(270)-4(125)-5(180)<0$. Increasing $j$ or decreasing $u$ only hurts. This uses $j\ge4$ already proved.

Delete all $U$ such centers, with $c$ paid companions. At $m=16-U$ the total extra room is at most
$$
 (m-9)\binom{m-1}4-\binom m5+U+c-jJ-(k-c)H-(16-j-k-U)B.
$$
Indeed the removed HM classes each contribute at most one loss, and the weight on the remaining points cancels. Formally maximizing at $k=4,c=U$ gives

| $j$ | $U=0$ | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
|4|299|290|193|72|
|5|162|200|139|43|
|6|25|110|85|14|
|7|−112|20|31|−15|
|8|−249|−70|−23|−44|

The columns decrease. At $U=2$ subtract at least 34. Decreasing $k$ costs 34, a missing companion costs 70, and with $k=4,c=2$ at least one remaining HM loses a leaf, costing 57. Indeed there are just five noncenters, so at most one singleton block. The two repeated centers are in different blocks and at least one has a surviving block mate. At $U=1$ the original room is at most the first column plus 83. These comparisons exclude $j\ge7$.

For $j=4,5$ the required one or two choices exist since four failures would cost $4(97),4(60),4(42),4(24)$ respectively. At $(4,1)$ use the original room $382<388$ instead. The thresholds are [840](Lower-Paid.md#two-more-size-tests), [672](wide-fifteen.md), [517](wide-fourteen.md), [390](wide-thirteen.md). At thirteen the near-triangle with one genuine outlier has size at most $405-20+1=386$, since even a single outlier forbids twenty members through an opposite pair. The last three thresholds give pure P or T. At 840 use the slightly broader two-list test below. For two choices with $b=0$ orient two intersecting triangles at a shared vertex and a different vertex, so one pair vanishes. For $b=1$ use one paid choice if available, otherwise both fixed choices coincide at the debt. At $j=4$ there is no debt.

For $j=6,U>0$ four failures cost strictly more than the room, so three choices suffice by the completion lemma and payment rule. At $U=0$ all six sizes are at least 911. Here one may use the [875 classification](trace-audit/Trace-Audit.tex), Sections 7–8. Alternatively use the original [911 test](nine16.py). Three P or T suffice, or three short lists of at most twelve. In the latter case every ordinary list has at most two entries since 25 buys neither the 56 surcharge for fewer common leaves nor the 27 surcharge for a longer list. The four remaining positive slots then cost at most $3(12)+2=38$, below the matching average threshold. This proves both exclusions, for nine units and for a double with seven units.

## Two special lists

For reference the precise broader test used here is the [two-choice calculation](Lower-Paid.md#when-five-classes-are-small). A fixed choice has at most eleven sites off its center (S), a triple with two outliers (T), or two four-set pencils without outliers (Q). A flexible choice has all but at most one member using two points of a triangle. At a vertex it gives the opposite pair with one outlier (P). Two live pairs must be disjoint or equal. There is **no** restriction between a pair and a triple.

After exchanges, with $k=1,2$ specials allow $4-k$ ordinary lists. For $q$ ordinary pencils pay $4(4-k)-3q$ sites and $q$ four-sets. Add 11 sites for S, one triple and two sites for T, two four-sets for Q, or one pair and one site for P. Use the [mixed table](mixed-lists.md#theorem), including unrestricted PT, and [disjoint PP](Opposite-Repairs.md#two-exceptional-families-together). For example PT costs $11,8,5$ sites at $q=0,1,2$ against $17,12,7$ allowed. PP costs $10,7,4$ against $17,12,7$. Merge equal pairs on the hit pool. With two Q and two ordinary pencils replace one four-set by its eight extensions, paying five four-sets and ten sites. Vanished prescriptions can be ignored, or replaced by dummy prescriptions respecting pair disjointness. The proof of the three-trace completion lemma does not use these broader tables.

## One more center with arbitrarily many unpaid units

**Theorem.** Suppose all weights are zero or one, $r=3$, and fix a projection deleting any subset of the three excess centers. One may include ordinary padding points provided that the projection deletions together with those centers use at most three points and there are enough ordinary points to finish padding. Throughout this selection theorem assume at least four ordinary points. Among the $j$ small classes at most $j-4$ admit the preceding S, T, Q or flexible P descriptions on this projection. Thus at least four fail, even when the number of unpaid units is large.

**Proof.** The unpaid set $D$ has size $b=j-4$. Fix a description for every eligible class. A fixed choice must be centered in $D$. Otherwise take it with the three excesses. Two fixed choices cannot use the same point of $D$, since one pays that unit and the other supplies the last excess. Each of these deletions includes the projection points and the large reservations at the deleted centers, as in the payment calculation.

Remove the fixed centers from $D$, leaving $U$. Every flexible triangle lies entirely in $U$. A vertex outside $D$ works alone, and a vertex already occupied by a fixed choice works together with that choice. The latter uses the unrestricted PT test when necessary.

Two triangles cannot coincide or meet in just one point. Center both at a shared vertex. The two opposite pairs are identical or disjoint, and one of the classes pays for that vertex. This contradicts the two-list test. Hence distinct remaining triangles are disjoint or meet in exactly two vertices.

Each connected component of their intersection graph is a clique. Indeed two triples meeting a third twice must meet each other. A clique either has a common pair or is contained in a four-set. To see this, start with $abc,abd$. A triple meeting both twice but missing the common pair must be $acd$ or $bcd$. Its presence forbids a new point. A clique of the first kind has at most its support size minus two triples, and a clique of the second kind has at most its support size. Components have disjoint supports. Adding the fixed choices back proves the bound. Equality requires the unused units to be partitioned into four-sets carrying all four triples each, including the empty partition. In particular, for one to three debt units equality uses only fixed choices. $\square$

This is a counting argument on the unpaid points themselves. No joint orientation of all the triangles is assumed. The proof uses three ordinary excess lists and at most two exceptional lists at a time. The assumption $r=3$ allows a single new center to finish the deletion.

## Consequences at five and six units

The [mass-eight proof](Lower-Mass-Eight.md#the-last-budget) uses a rank-four estimate beyond the selection argument. Its closing comparison checks out. With at most four HM classes among ten large classes, room is at most 454. Four sizes at most 839 and one at most 799 cost 428 extra, leaving 26. A second such low size costs 40, while a long large list costs at least 27. With neither, avoiding four-extension assignments to the unique low class gives at most $70+4(13)=122<126$ deletions. This is conditional on the cited five-class reduction and the repair and approximation bounds. The [unit reduction](Lower-Units.md#theorem), [seventh-unit exclusion](Lower-Seven.md#theorem) and [six-mark block exclusion](Lower-Six-Block.md#theorem) on [the later main snapshot](https://github.com/Jason1649/Math/commit/ae6d7edebf459b3f06c93e042ba31913684ed3cb) now leave five or six units and no marked HM center. The still later [column count](https://github.com/Jason1649/Math/blob/8ad0ab6fc6e322daac5272bb2263078c3042ddfa/research/marked-coloring-costs/stahl-next/Lower-Six-Columns.md) forces at least three marked four-leaf assignments at six units. I reproduced its numerical table separately. The argument below does not use that count.

Take $r=3$. On the original ground and on projections deleting one, two or three excess points, the theorem gives four small classes of size at most $839,671,516,389$ respectively. The four may vary. For the original ground the [799 theorem](Lower-Eight-Hundred.md#theorem) increases the extra cost to at least $4(97)+40=428$. For the other three grounds the extra costs are at least $240,168,96$.

The three excess centers are distinct. Otherwise delete two points covering them, padding by an ordinary point, and remove the three excess classes and the reservations there. At most five lists contribute at most twelve losses each. At fourteen the retained palette is four above remaining weight, giving room at most $4(715)-2002+60=918$. The small classes alone need at least $5(157)+168=953$, using [at least five small classes](Lower-Five.md#theorem).

Let $m$ of the three centers be marked. Delete all three with their reservations. Each of the $3+m$ removed classes contributes at most ten entries on thirteen by the [tail description](Lower-Five.md#charging-subsets-of-the-three-centers). A four-set has nine extensions there. The small classes need $82j+96$, against at most $693+10(3+m)$ before charging any remaining large classes. For $j\ge8$ at most five large classes exist, so $752>743$ suffices.

Suppose $j=7$. The small classes already need 670. At five units there are five large classes. With $m=0$ two retained large classes cost at least $2(53)$ against room 53, since no ordinary assignment remains and marked HM is impossible. For $m=1$ the retained marked class costs at least 63 by [the five-unit restriction](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark), so equality is required in $670+63\le693+40$. All four removed classes would have ten entries each, costing at least 402 apiece on the original ground by the [seven rows](Lower-Five.md#charging-subsets-of-the-three-centers). Together with the remaining marked class this costs $4(402)+348>5187-7(429)-428$. Thus $m=2$, as $m=3$ requires six large classes.

At six units there are six large classes. An ordinary HM center would give a fifteen-point projection with room at most
$$
             3003+1-7(270)-5(180)-240=-26
$$
if it is the only ordinary HM. If there are two or more, project away two such centers instead. There are at most three. Even allowing one remaining HM, the fourteen-point room is at most
$$
             1573+2-7(157)-69-3(103)-168=-70 .
$$
Thus no HM occurs. Original room beyond the four failures is
$$
             5187-7(429)-6(292)-428=4.
$$
All large lists have at most two entries. Exactly three small classes are eligible at 840, and the other four include three of size at least $839-4=835$. Indeed another failure costs 97 and a second class at most 799 costs 40. By equality in the selection theorem at $b=3$, the three eligible classes have fixed descriptions at three distinct unpaid marks.

Take any of the three classes of size at least 835 among the failures. The [830 test](Lower-Five.md#the-size-gap) supplies a center with at most 22 exceptions or a pair covering all but two. A paid center works alone. At an unpaid center take also the fixed choice there. After exchange we have at most two such special lists. With both present allow four additional entries. For the 22-site case the bills beside S, T, Q are respectively 37 sites, a triple and 28 sites, or two four-sets and 26 sites. For a pair with two outliers the bills are a pair and 17 sites, a pair and a triple and eight sites, or a pair and two four-sets and six sites. These fit the mixed table, including arbitrary PT. With just the new list allow six further sites, and with just the old one use the two-list test. This contradiction excludes seven small classes at six units when $r=3$.

## What the original programs certify

I used the files at `93372ed7` for the six-entry replay. The handoff is four commits beyond the first specified revision. In particular it already uses the fourteen-point choice at $U=2$, including **both** HM centers, and the strict comparison $84>51$. The earlier [proof diff](https://github.com/Jason1649/Math/commit/6a43daa1d45102c9cd47db41d41ade176ecf95ed) by itself does not describe the entire replay.

* `four16.py`, `two16.py`, `nine16.py` passed with assertions enabled. The imported high-profile calculation returned $(d,a,u,k,R)=(0,5,5,4,110),(0,6,4,3,55),(0,6,4,4,25),(1,4,5,4,75)$. The three wide-ground Python checks also passed. In the two-list bins the four-set substitute is valid only for an actual core of size at least four. A smaller core with a short list must be charged in the weaker core bin, where the size allowance still covers it. The independent mass-nine proof above avoids this substitution.
* Compiled with `g++ -std=c++17 -O3 -march=native`, `opposite_pairs.cpp` returned $17,12,7,2$ and $21,15,9,7$. The four rows of `opposite_three.cpp` were $12,7,2$ / $14,9,5$ / $15,9,5$ / $12,7,2$. The two-pencil counts were 960, 1212, 5695 and 63040. The six-row stage of `seven_lists.cpp` tested 163161 prefixes. Of 16723961 final extensions, 1307 needed the fallback. There were no failures.
* Pairing the first unused point with every free partner enumerates each perfect matching once. The descending pool update preserves the previous lower pool. Ignoring matchings retaining more than two pencil bases only weakens a sufficient certificate. The zero mask is unused as a site and its retention bitset is empty, so complementing it imposes no hit. The third prescription is filtered into every pool before applying the first two. For any nonempty union of pools $B_i$ with $i$ retained bases, the certificate compares the maximum frequency of any one five-set times the site budget with $\sum_i(10-4i)|B_i|$, strictly. It works with repetitions.
* To check completeness take the lexicographically least integer-mask sequence over point permutations and allowed row permutations. For any prefix, equal membership vectors give cells. Exchanging a selected higher bit for a skipped lower bit in the same cell would improve the next mask without changing the prefix. Sorting the interchangeable suffix cannot worsen it. This proves the prefix restriction and nondecreasing pencil order simultaneously. For the seven-list canonical filter the same minimum has minimal prefixes, since a better relabeling or reordering of a prefix improves the entire sequence after sorting. Splitting each cell into selected then unselected points implements exactly the minimizing bit order. Equal masks are allowed. **This proves coverage only for the encoded disjointness conditions.**
* On later main the replays `lower16_unit_profiles.py`, `lower16_block.py` and `lower16_six_block.py` reproduced the reported filters, including 47 splits and eight propagations for seven, and 17042 four-choice tests and 23 final profiles in the marked-HM exclusion at six. Those computations are separate from the historical replay.

The open case for the selection argument begins when two or more new centers are required. One can then pay a unit with a fixed triple and encounter a second live triple from another center. The one-center counting proof cannot ignore that interaction. At three excesses the next question is whether the two repeated marked assignments forced at five units and $j=7$ can coexist on their common thirteen-point projection.
