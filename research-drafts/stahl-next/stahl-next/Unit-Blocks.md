# Six common names without a double

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Consider a minimum-mass first failure with unit marks at orders 16 through 27. Work with maximal classes. A block here is a set B of six marks on which the six five-subsets have one identical palette L of size six. Every marked Hilton–Milner center supplies a block by [one-exception repair](repair.md#one-exception). The argument below also detects blocks without specifying any center.

## Finding a block

Let V be the complement of B and let O consist of the colors actually used on five-sets of V. Put N = n − 6. If just six colors are missing on V then B is a block. Indeed every facet needs six names and each of these names is missing on V. More generally if six colors are missing on the wholly ordinary ground, **every** six-subset of marks is a block with the same palette. In that case every member of those colors contains at least z − 4 marks, since it meets every five-subset of the z marks.

For z at least seven this equality excludes every marked HM class, since a forced pair extends by three ordinary points. More generally **every block color has at least two points of B in each member**, by intersection with the facets. Thus its transversal pairs are entirely in B, by maximality. Also any color with a transversal pair in B belongs to L. These statements apply with other marks present. In particular at seven or eight marks, even a single marked HM center forbids every transversal star having a pair inside its block and a leaf outside that block. At a common color of two blocks, all transversal pairs lie inside the intersection.

## A test on each complementary four-set

Now take exactly six unit marks, so the colors outside L number N − 3. Write A for the number absent on ordinary sites. Fix two marks a,b and let T be the other four. If two colors of L both miss every T+v for v in V, then **A is at least seven**.

Indeed the ordinary sites and the two columns X+a,X+b on ordinary four-sets X use only names outside L. Each T+v needs five names, so at least one lies outside L. That name cannot serve any of these ordinary or column sites avoiding v. If A were six then all N − 3 names outside L would be used on ordinary sites, and every v would cost at least one name on deletion. This contradicts [the two-column lemma](two-hm.md#two-columns-with-a-name-lost-at-each-point).

Equivalently, when A is six, for **each** T there is a v such that T+v has at least five names from L. Consequently

* every pair of marks is transversal to at most one class, since a class with transversal ab misses every T+v,
* the total number of transversal pairs across the six colors is at most fifteen,
* at most one marked HM copy exists. Its five pairs leave ten for the other five classes,
* more strongly at most one core class can have a marked center with no exceptions containing exactly four marks. Two such classes violate the test on deleting their centers, padding by any other mark if they agree. This includes a three-leaf marked star with precisely two exceptions. One is the facet missing its center. The other must meet that facet exactly in the three leaves, since a fourth common point would give another transversal pair.

The last bound also applies to any pair of stars with that exceptional property irrespective of their numbers of leaves. If the test forces A at least seven, the [ordinary cycle](thirtytwo.md#hiding-classes-on-a-cycle) has slack at most four, excluding offset five even with zero pure copies.

## Counting the simultaneous obligations

At any z with a block B, put r = z − 6. For each pair ab in B let h(ab) count block colors missing all extensions of its complementary four-set by one point of V. At each v outside B the site T+v needs at least

    max(0, h(ab) − 1 + weight(v))

names outside L. Each such name is unavailable on the ordinary and two-column sites avoiding v, where ordinary here means inside V. Thus for any D inside V the union of the required outside names over v in D is lost on restricting this system to V minus D. This uses a single pool of N − 3 + r colors. In particular if h(ab) is at least two, each of the r further marks needs at least two outside names.

One can bound this union simultaneously across pairs. For a color C outside L let I(C) be the intersection of all its members contained in V, taking V for an empty list. Every extension T+v in C needs v in I(C). For each pair ab shrink I(C) further by intersecting with every X for which X+a or X+b is in C, and denote the result by I(C,ab). Therefore

    sum over ab of [ (N−r) max(0,h(ab)−1) + r h(ab) ]
       ≤ sum over C outside L and ab of |I(C,ab)|.

This is an incidence condition on actual classes. For example a transversal pair joining a to v forces I(C,ab) into {v} by considering every X through v. Two different such neighbors force it empty. A transversal pair in V bounds I(C) by its endpoints. These bounds charge the same outside color across all fifteen pairs. They do not by themselves settle the larger-slack cases.

## A repeated center lowers the intersection bound

There is a strengthening of the [four-exception inequality](thirtyfive.md#four-distinct-intersecting-exceptions) in **all twelve orders**. Let x be a marked HM center with exception J. Among the distinct exceptions at ordinary HM centers, any pairwise intersecting collection meeting J and avoiding x has size at most **three**. Here each exception must meet J.

Indeed suppose there are four. Their four ordinary centers are distinct and avoid the four exceptions by ordinary exchange. Adjoin x to make a five-set X. None of the five chosen classes serves X, since J consists of marks and all four ordinary exceptions avoid X. The site X needs two other names. Delete X, the five chosen classes and those two names, which have no members off X. Restore all five exceptions in one intersecting class. The net saving of six colors pays for five points and one unit, a smaller failure.

If x repeats, the condition of avoiding x is automatic. For if an ordinary exception F meeting J contains x, both copies serve F and neither serves F−x+v at its ordinary center v. This violates the one-name loss in exchange. The same argument with one marked copy excludes x from a split pure F meeting J, since the other ordinary copy is also lost.

In particular, with six to eight marks and a repeated x,

* each of the five leaves in J belongs to at most three distinct ordinary HM exceptions,
* at most three distinct pure exceptions occur, and none contains x,
* for every odd subset D of J the number of distinct ordinary HM exceptions containing a strict majority of D is at most three.

For example the sum of the five leaf degrees is at most fifteen. These are simultaneous inequalities. With two repeated centers apply them to both leaf sets. For a single center they still hold after discarding exceptions through that center.

## When all marked centers share a block

At seven or eight marks with a repeated marked center x, write H for the marked HM copies in its block and P for the number of ordinary pure copies in the entire system. Suppose first that x is the only center in the block. Then

    A ≥ 6 + H + P.

There are at least six five-subsets of the marks avoiding x. Avoid J and the at most three distinct pure exceptions. Six names there are disjoint from the H and P classes. Every one of these names is absent on ordinary sites.

With several centers in this block and z at least seven, omit all its centers and select any five remaining marks using a mark outside the block, whenever possible. Such a site misses all H classes. If it is not a pure exception the same conclusion follows. Even if it is pure one obtains the bound with its multiplicity subtracted. Independently, omitting x alone always gives the bound with H replaced by the multiplicity at x. In particular the repeated-center alternatives in the [profile table](Coexistence.md#four-profile-checks) must satisfy these restrictions as well as the ordinary cycle bound.

## Revised ceilings at 27

Use the [four-profile proof](Coexistence.md#four-profile-checks) first, then run `python3 -B unit_profiles27.py` with the [refined checker](unit_profiles27.py). The entries are upper bounds on u by number k of distinct marked HM centers. Keep the preferred choice at six units.

| Units | k = 0 | k = 1 | k = 2 | k = 3 |
|---|---:|---:|---:|---:|
| 6 | **13** | 15 | | |
| 7 | 13 | **14** | 15 | |
| 8 | **12** | 14 | 16 | 17 |

At eight units equality at 16 with two centers requires **both** to repeat. Equality at 17 with three requires four small classes, none with two exceptions, and at least four assigned four-leaf centers. The six projected rows have (d,a,f) equal to (1,4,4), (0,5,4) or (0,5,5), each with one or two repetitions. These are necessary conditions only.

### Which exceptions really survive

At each old ceiling the replay rules out coincident unassigned centers. As before delete U = u − k points, including h repeated marked centers, paying for their companions. The remaining order m here is 13 or 14. Of U − h deleted ordinary HM classes the old allowance gave each one loss. Each actual loss needs its entire exception on the m surviving points. Each point belongs to at most four distinct such exceptions by ordinary exchange and the four-exception bound. When h is positive, take one repeated center. All five of its leaves survive because another repeated center is in a different block and outside this block. Their degrees are at most three by the new bound. Thus the number of distinct surviving exceptions is at most

    floor((4m − 5 [h > 0])/5).

Only split pure exceptions can contribute a second copy. There are at most four, at most three with repetition and at most binom(z−k,5) since they avoid every marked center. Indeed a five-set of marks meets each five-leaf set here. With six units and a marked center there are none by commonality. Subtract the resulting guaranteed number of vanished exceptions from the old room.

### Spending the same room only once

Use [the extra charges](triple-mass.md#two-further-charges-under-restriction). Enumerate the number of long four-leaf classes, the number of three-leaf classes with at least four exceptions, and the number with exactly three. Charge one, two and one units respectively, each unit worth binom(m−8,2) − 1. For each such choice divide the leftover room by the difference between the triangle charge and the nonpair charge, rounding down. This bounds the number among q = j − c small classes that can project at or below triangle size. All others have three original exceptions by projection. This is why even choices using fewer charge units must be tested separately.

Restart on the original ground. If at most two classes are still unpriced, use [sorted centers](sorted-link.md#local-exception-budgets) with those classes left intact. With zero or one intact count on ten points, with two on eleven. A long four-leaf class costs at most the ground size minus four, and a three-leaf class with four or more exceptions at most the ground size minus three by [the tail bound](projection.md#longer-lists). Fewer than 126 losses on ten leave an intact complementary pair, so the first ten sorted center counts minus weights sum to at least two minus the number intact. A positive eleventh count would exceed the total. Thus at least eleven counts are nonpositive, impossible for zero or one intact. With two intact, eleven such points require at least 85 losses.

If at least all but three are priced, choose the cheapest all but three at square costs 1,2,3,4,5 for HM, two exceptions, three exceptions, a long four-leaf class and a longer three-leaf class. The last case uses at most four individual sites or a four-set and one site. Cost below 42 is impossible by [the sorted square argument](triple-mass.md#two-further-charges-under-restriction). Indeed on ten or eleven the raw loss is at most 7/4 times this cost. Exactly eleven nonpositive counts would leave at least one unit beyond base demand there. Twelve nonpositive counts contradict the [square bound](square-cover.md#theorem). Independently select all large classes, the c two-exception small ones and just enough of the projected three-exception classes to reach all but three, using [mixed matching deletion](deletion-prices.md#theorem) with K equal to total weight and charging a triple for each longer three-leaf class.

The refined row counts in table order before lowering the three ceilings are 0,19,71,0,149,0,95,17,6. They count profile and repetition choices, not covers.

## Eliminating both repetition peaks at eight units

**At order 27 the eight-unit bounds for k = 0,1,2,3 are in fact 12,14,15,16.** We now exclude all seventeen rows at k = 2, u = 16 and all six at k = 3, u = 17 from the preceding calculation.

At k = 2 both centers repeat, so belong to different blocks. At k = 3 the three centers cannot belong to one block. Indeed then h = 1 and deleting the repeated center shrinks both companions in that block, costing an additional 2 times (binom(7,3) + 1) = 72 in the thirteen-point test, where the replay charged zero shrinkage for h = 1 and has at most 44 room. Here each surviving HM loses a leaf and its exception. Thus we have two blocks in either case, one of them D with a single center r. In the three-center case there cannot be three singleton blocks since all would have the same five noncenters as exception.

The blocks intersect in exactly four points. With two centers their leaf sets are different five-subsets of six noncenters. With three centers D contains all five noncenters while the other block has four. Write T for the intersection.

### Three assigned classes outside the palette

Among the f distinct assigned four-leaf centers off the HM centers, **at most one** can have its assigned class in the palette of D. A center outside D cannot, by its forced pairs. At a center y in T, all four leaves would have to lie in D. At least one would be in T, since D minus T has only two points. Its pair with y forces membership in the other block palette as well. All four leaves would then lie in T minus y, impossible. This leaves only the one noncenter of D outside T.

Thus three assigned classes outside the palette exist whenever f is at least four. The checker gives just one further possibility, at k = 2 with f = 3, j = 4, d = a = 3, c = 0 and room at most 33. If any small class projects above triangle size, take it with the sixteen HM classes and six other large classes. The sorted square cost is at most 16 + 3 + 12 + 2 times 3 = 37, since at most three extra charge units fit and each raises square cost by at most two. This contradicts 42. Thus all four small classes spend at least 4 times 8 = 32 extra, leaving at most one unit of numerical room.

If a four-leaf assigned class at y belongs to the D palette it contains D minus y as an exception. Its leaves Q lie in that facet. The point r is deleted since both centers repeat. If r is outside Q then every surviving member through y meets Q by intersection with the facet, and at most eight exceptions survive. Hence size at most 425 + 8 = 433. If r is in Q no exception survives. Through y one may meet the other three leaves, or must contain the fifth point of the facet and meet a second exception Q+i with i outside that facet (otherwise the class has a fifth leaf). This gives at most binom(12,4) − binom(9,4) + binom(7,2) = 390. Both bounds cost at least nine beyond the size allowance 442, impossible even without charging for length. Thus here too three assigned classes are outside the D palette.

### The two columns on thirteen points

Perform the same deletion to thirteen, removing all u HM classes and paying one unit at each marked center. There are five or six residual marks, namely all noncenters. Pay for the three assigned classes just found by their three distinct units as well. The resulting losses total at most u + 3 times 9, since a fixed four-set on thirteen has nine extensions. At least two of the five noncenters in D still have weight one. Use them as columns.

Let H be the multiplicity at r. Exactly H of the six D names were removed. Indeed ordinary-centered HM classes have an ordinary transversal endpoint, and the other marked centers are outside D. Every surviving D name is absent on both columns when the four ordinary choices are taken from the complement of D on the thirteen points. These choices may include other marks, which only raise demand. Thus at most

    26 − u − 3 − (6 − H)

names are available.

If H = 2, eight points remain outside D and at most three names are available. For each of the seventy four-sets use it in the first column and its complement in the second. The sites are disjoint, so at least one loss is required per pair. No site is reused. If H = 1 then k = 3, since both centers repeat at k = 2. Seven points lie outside D and at most one name is available. Each of the seventy sites needs at least two names. Either way seventy losses exceed the allowance of at most 44. This finishes both exclusions.

## Uniform bounds in all twelve orders

For a first failure with only unit marks at **every order from 16 to 27**, the following are upper bounds on the HM count u. The six-mark row uses the preferred saving.

| Units | k = 0 | k = 1 | k = 2 | k = 3 |
|---|---:|---:|---:|---:|
| 6 | n − 14 | n − 12 | | |
| 7 | n − 14 | n − 13 | n − 12 | |
| 8 | n − 15 | n − 13 | n − 12 | n − 11 |

In particular for seven and eight marks **u − k ≤ n − 14**. This counts copies after one free choice at each marked center. The six-unit single-center branch retains the earlier bound.

Start with u − k ≤ n − 13 by [paid deletion](deletion-prices.md#theorem). Run `python3 -B all_unit_blocks.py` using [the range replay](all_unit_blocks.py) and [the common profile calculation](unit_profiles27.py). Use the same proof as at 27. At sixteen the six-mark test allows all six assignments, dispensing with the seventeen-point trace restriction. Below eighteen the projection theorem has no two-exception row above triangle size, so use c = 0. The final order in the projection step is thirteen for the equality test and fourteen for the extra test at eight units without marked centers.

Only the two eight-unit branches with two and three centers need the complementary columns after this replay. For the orders in ascending order their respective row counts are

    0 0 2 2 2 2 4 5 7 12 13 17
    0 0 0 0 0 0 0 0 4  6  6  6

For k = 2 both centers repeat and f is at least four except in the same three-assignment case with room at most 33. Its sorted cost is still at most 37 since u only decreased. For k = 3 there is a repetition, f is at least four and room is at most 44, ruling out the common block as above. In the column argument the initial count is n − 1 in place of 26 and u = n − 13 + k, so the number available is unchanged. The loss allowance can only decrease. This proves the table. These are bounds on a first failure, not exclusions of the three supports.
