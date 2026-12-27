# How much of a facet palette can disappear?

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The four common names

At **24 through 27** in a minimum-mass first failure with six unit marks, let two ordinary-centered HM classes have the same purely marked exception E. Their centers may agree. Then the **other four names at E occur on all six marked facets**. Every member of each of the four contains at least two marks. In particular the same four names work simultaneously for every repeated pure exception.

The mechanism is a capacity bound on the actual names lost from one column. It does not require any marked HM center.

## A bound for any facet

Let N be the number of ordinary points, with N at least ten. Fix any facet E, let i be its omitted mark and let L consist of six names on E. For this argument take L to be the entire palette if it has size six. If larger, use the entire palette and pad the outside names to N − 3 by dummy names. Write H(v) for the set of names outside L used on at least one of the five sites E−j+v as j varies in E. Use maximal classes and full palettes. Then

    sum over ordinary v of min(2, |H(v)|) ≤ N + 9.

In particular the same bound applies when replacing |H(v)| by the largest positive shortfall below five of the L names on one of those five sites.

Choose up to two distinct names at each v, attaining the left side. For each outside name collect its assigned points in a block. Any original member avoiding E contains that entire block. There is such a member by maximality since the name misses E. Thus every block has size at most five. On ordinary five-sets and on the i-column (i plus four ordinary points), each use of a name contains its block and only outside names occur. Each ordinary point is in at most two blocks.

### The cycle count

Call blocks of size at least two large. Let r count them, h count empty blocks. Pick one edge in each large block to minimize the number of cycle components of the resulting multigraph, counting a parallel pair as a cycle. The maximum degree is two. A cycle uses only blocks of size two. Indeed if a contributing block has a third point, it lies outside the cycle since every cycle vertex already belongs to two blocks. The third point has graph degree at most one since its block did not select it. Reroute one endpoint to this point to break the cycle without making another one.

Write c for the number of cycles. Delete one edge per cycle and extend the resulting paths to a cyclic order of all ordinary points and i. At least r−c names disappear on stable five-sets. The Schrijver bound requires N−7 names on this cycle. Hence r−c ≤ 4. Writing b for a block size, we obtain

    sum over large blocks of (b−1) ≤ 4(r−2c) + 2c ≤ 16−2c.

Indeed each cycle uses at least two blocks with contribution one. The total assignment count equals N−3−h plus this sum.

### Excluding the last four values

Suppose the total is at least N+10. Then h ≤ 3. If c is positive the bound forces c = 1, h ≤ 1, r = 5, with two size-two blocks forming one parallel pair and three further blocks of total deficit at most one from size five. At least eight points have no singleton block. Choose four of these avoiding one endpoint of the parallel pair and one point of any size-four block. Only h names can serve their i-column, a contradiction.

Otherwise r = 4 and the sum of the four deficits 5−b is at most 3−h. At least 7+h points have no singleton block. If h ≤ 1, choose four of them avoiding whole large blocks by omitting one point from each block of size below five, at most three omissions. The i-column needs two names and only h are available. If h = 2, choose nine points without singleton blocks. Choose four of them avoiding the possible size-four block and with the complementary five unequal to any large block. At most four of the 126 choices have a forbidden complement and at most one contains a large block. The two empty-block names are needed on the four with i, leaving none for the five.

If h = 3, take ten points without singleton blocks. Every large block has size five. On five-subsets of the ten other than the at most four large blocks, select a serving name, necessarily one of three. Any two such sets differing in one point have the same name, since the complementary four points of their union with i require two of the three names. The exchange graph stays connected after the forbidden sets are removed. Indeed start with an ordinary exchange path. The neighbors of a vertex F form a five by five array indexed by the removed and added points, with rows and columns cliques. Even after deleting three other vertices this array is connected via any intact row. Thus in restoring a path one can bypass forbidden vertices one at a time, avoiding previously bypassed vertices of the forbidden list (equivalently delete the vertices successively and preserve connectivity). All allowed sets therefore have the same name, impossible since at least one complementary pair survives.

## Applying the bound

The shared HM exception E is tight by [ordinary exchange](thirtyfive.md#four-distinct-intersecting-exceptions). At each of at least N−2 ordinary points v outside the two centers, both HM names miss all five exchanges E−j+v. Thus |H(v)| is at least one. If any other name on E has a member with only one mark j, then j lies in E. Outside its four ordinary points that name misses E−j+v too. We would need at least

    (N−2) + (N−2−4) = 2N−8

assignments. This exceeds N+9 for N at least eighteen. An ordinary member was already impossible by intersection with E. Every remaining member therefore has at least two marks, meets each facet, and maximality inserts every facet. The two pure names serve only E among the facets, so the common four are unique. For coincident centers the same proof gives 2N−6 and works already at N at least sixteen.

## The entire four-mark layer is forced

In fact every member of each of the four remaining colors contains at least two points **of E itself**. If its only point in E were j, the identical argument works with its at most four ordinary points. This has three consequences.

* Every four-subset of E extended by **any** outside point belongs to all four colors, by maximality. Thus there are 5(n−5) simultaneous memberships in each color, even when neither center is present.
* Any transversal pair of one of the four lies entirely in E, since it can be extended by three ordinary points. Conversely any color with a transversal pair in E serves E and cannot be either pure class, so belongs to the four. At a marked center in E there are at least n−5 exceptions, by using the four other points of E. With several repeated exceptions all transversal pairs of the four colors lie in their intersection. Every marked transversal pair outside that common core has to contain **every** omitted index of a repeated exception.
* A third copy is impossible by the first assertion, since a pure class has members with just one point of E.

There is also a constraint on actual palettes off the two centers. At least N−13 ordinary points v have one and the same outside name supplying all five E−j+v for that v. Indeed there are at least N−2 points needing an outside name and at most eleven of them can have two or more by the assignment bound. Every member of this outside color avoiding v contains at least two points of E, since it meets all five sites. The outside name is allowed to depend on v. Each name can account for at most five such points.

## At most one repeated pure exception at 27

Take the preferred six-unit saving, so [no marked HM class](Fourteen-Columns.md#the-marked-hm-branch-at-six-units-is-impossible-at-27) occurs. Suppose the two repeated sites omit i and j respectively. Write T for the four other marks. By the preceding argument their four common colors have all transversal pairs inside T. Every other color has at most one marked transversal pair, namely ij. In particular eight pairs (between T and the two omitted marks) have zero such colors.

### Four leaves

There is no marked four-leaf star. A star entirely on marks cannot fit inside T or have all pairs equal to ij. For four ordinary leaves use [the joint erasure](Rainbow-Joint.md#four-ordinary-leaves-at-27). A mixed star must lie outside the four common colors. Its only possible marked pair is ij. Say its center is i and its leaves form Q consisting of j and three ordinary points. It misses the facet E omitting j, since it cannot be one of the four common names or one of the two pure names at E.

No ordinary center x of a pure copy at E lies in Q. Otherwise the mixed class occurs at E−v+x for v in E different from i, contradicting [exchange](thirtyfive.md#four-distinct-intersecting-exceptions). Apply [ordered repair keeping the survivors](repair.md#keeping-the-surviving-exceptions) at Q+i. As in [the mixed trace proof](split-traces.md#a-four-set-missing-the-exception), at least two extensions survive and all surviving extensions add a mark of E other than i. The replacement therefore serves E while retaining all forced mixed pairs. Both pure copies are unchanged since neither occurs at Q+i. Enlarge again to maximality. The four-common-name theorem at E now forbids the replacement, which has a member with only one mark. This works also for copies at the same center.

### A sharper allowance

For a common star with three marked leaves its center y and leaves exhaust T. Write Q = T minus y. Among members off y all contain Q, leaving two points to choose among i,j and the 21 ordinary points. There are 43 choices using i or j. A through-y member missing Q must contain both i and j since it needs two points in each repeated facet. The remaining two points are ordinary. These ordinary pairs and the wholly ordinary pairs extending Q off y are cross-intersecting. Their sizes sum to at most 210 by pairing opposite vertices in the regular bipartite disjointness graph (equivalently count neighbors). Thus there are at most **253 unforced members**. At any marked center of a common class the exception count exceeds three by the forced four-mark layer.

### Replay

Use [case 5](thirtyfive.md#replay) as an upper allowance for both two splits and a split with a coincident repeat. There are at most four primary pure names, at most two split second copies and at most one coincident second copy by [the matching argument](Shared-Crossings.md#a-compatibility-obstruction-lost-in-every-scalar-test). The palette bound gives at most five pure copies and forces [trace case zero](Coexistence.md#a-common-palette-and-the-ordinary-cycle) since at least four are present. There are no third copies by the four-name theorem. Thus the case 5 upper limits suffice without its historical lower condition on the number of distinct exceptions. In particular the two lower prices in the replay use (2,1), since two distinct sites repeat and at most one repeat is coincident. The total HM bound is thirteen. The marked four-leaf deletion budget is zero.

Designate four common classes in the [core calculation](Fourteen-Columns.md#certificate), retaining the pair surcharge. Charge the indicated price per empty pair in the local pair minimum and add eight times that price to demand. Each [row](two_repeats.txt) lists inclusive edge endpoints, core price, empty-pair price, eight tail prices and the usual order-28 vector. The [integer replay](check_two_repeats.py) covers all edge counts through 120 and excess through 240. The ten numerators are positive with minimum 162209773. Thus at most one pure exception repeats and at most five pure names occur, with all but at most one primary.

## Even one pure exception forces overlap at 26 and 27

At N ≥ 20 let E be a pure exception with center x. Remove its HM name from the tight palette, leaving five names R. **For each j in E at most one name in R has any member meeting E in just j.** Thus the same four names (depending on j) occur on every extension of E minus j. This includes the neighboring marked facet, whether tight or slack.

Indeed suppose two different names had such witnesses. For each ordinary v other than x the pure name misses E−j+v. Each witness avoiding v costs one more missing name, hence one outside name since the demand is five. The truncated count pays for both witnesses simultaneously, even if they coincide as sets. Each avoids at least N−1−4 ordinary points other than x. This requires 2N−10 assignments against the bound N+9. Maximality now proves the extension assertion.

### The possible systems of five names

Suppose no pure site repeats. Index the pure sites by their omitted marks i and write R_i for their remaining five names. No pure name occurs in any R_i. For any i and j the sets R_i and R_j share at least four elements. Consequently either

* four fixed names belong to every R_i, or
* all R_i are contained in one set of six names.

Indeed for distinct palettes write them as D+a and D+b with |D|=4. Any palette missing a point of D must contain both a and b and three points of D. Once such a palette occurs, any palette containing D must add a or b to meet it in four. This proves the dichotomy including duplicate palettes.

There is additional incidence information in the second case. If at least three different five-subsets of the six occur, **each other marked facet contains at least five of those six names**. Four would have to belong to every one of the five-subsets, whose intersection has size at most three. In the first case, if a neighboring facet drops a common name, it must take every additional name from the pure palettes and the other three common names.

More precisely, whenever a name in R_i is absent from the facet omitting j, a witness disjoint from that facet meets the facet omitting i only in j. Thus the other four residual names are forced on the entire family of extensions of the common marked four-set. For two different residual palettes these are exactly their four shared names. This conclusion concerns the full classes before any trimming.
