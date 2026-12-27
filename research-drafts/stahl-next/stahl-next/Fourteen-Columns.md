# Four columns on nine points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The bound

Take a minimum-mass first failure with six, seven or eight unit marks at any order from 16 through 27. Suppose there is a [block](Unit-Blocks.md#finding-a-block) D of six marks with common palette L. A marked HM center suffices. In fact if any six names are common on the six facets, even with further names present, use those six as L.

Keep D and m = 8 or 9 points V outside it. Suppose we can erase colors outside L and points outside D, leaving at most m − 3 + w colors outside L, where w is the residual weight of V. Keep unit demands on D. Count losses on sites X+i with X a four-set in V and i in D.

Choose any four columns C inside D. Write t(F) for the number of these sites belonging to a surviving color F outside L. Then

    sum over F of (4 binom(m−1,3) − t(F))
        ≤ losses + 4 binom(m,4) (2 − 12/m).

Each summand is nonnegative. Indeed no name in L can occur since its members meet all six facets. Demand totals 4 binom(m,4) (2 + 4w/m). For m = 8, pair each X with its complement. A color can occur at most four times on this pair of rows since a use on each side forces all uses to have the same column. For m = 9 order V uniformly around a circle. The nine length-four windows, read with stride four, form an odd cycle of disjoint neighbors. At each window write the number of columns using F. A window with at least two requires both neighbors empty. If there are no empty windows the sum is at most nine. Otherwise partition the nonempty windows into runs, allotting each run its following zero. A singleton run costs at most four, a longer run costs its length. Four singleton runs give at most sixteen. With at most three singleton runs the sum is at most 9 + 2 times 3 = 15. Taking expectations proves the bound of 16 times 126/9 = 224. Subtract demand to finish.

In particular **any two distinct surviving colors outside L together must supply at least 140 sites at eight or 112 sites at nine, less the losses**, on every choice of four columns. This follows by bounding the other m − 5 + w names. Their weight contribution cancels exactly.

## Incompatibility at fourteen

Suppose u − k = n − 14. Use the [distinct unassigned center test](unit_profiles27.py) when applicable, or simply assume the unassigned HM centers are distinct. Assume at most one repeated marked center in D and that all other marked HM centers are outside D. Here take D to be an HM block with exact facet palettes. Every HM centered in D belongs to L since it serves a facet. Every HM centered outside D misses at least one facet.

Erase just the HM classes outside L. For each marked center outside D pay its first copy with its unit, then delete each remaining outside center and its class. All deleted points now have weight zero. The number of points deleted is u − k minus the number of repetitions inside D. Thus the outside order is eight or nine. The number of outside names starts at n − 15 + z, where z is the number of marks, and is exactly m − 3 + w after deletion. There are at most u losses from the erased exceptions. This calculation also works for u − k = n − 13 with one repetition in D, and for u − k = n − 15 with none there.

Consequently **at most one non-HM color outside L can have a center in D with all exceptions through a fixed triple**. Centers may coincide. Otherwise omit both centers from C, padding the omissions if necessary. Each of the two colors contributes at most 4(m−3) sites if the triple is outside D, at most binom(m−2,2) with one point in C and zero otherwise. Even twice 24 plus 17 losses is below 112. This also rules out two arbitrary exception lists with combined size below the corresponding threshold less u. The same proof allows any additional losses up to the strict gap.

At eight marks with two different HM blocks, the intersection has four points if the two singleton blocks have distinct leaf sets, or if the partition is two plus one. A four-leaf class assigned at any point in that intersection lies outside both palettes by [the common-pair argument](Unit-Blocks.md#three-assigned-classes-outside-the-palette). Thus at most one such assignment occurs. In particular at fourteen the two separate centers allow f at most three, and the two-plus-one partition allows f at most two. These are necessary conditions only.

## A witness outside the ordinary restriction

**With six unit marks and a common palette L of six names on every marked facet, every four marks T extend by some ordinary point v to a site served by at least five of those six names.** Here require that the facet palettes equal L. This holds at every order n at least fourteen in the first-failure setting. In particular **a marked HM center at six units never repeats**.

Write a,b for the complementary marks. Let V be the N ordinary points. Outside L there are N − 3 names. They alone must cover the ordinary five-sets and the two columns at a,b, since every name in L meets every facet. Suppose each T+v uses some name outside L. Choose one such name for each v and assign v to it.

Two facts suffice.

1. Every use of a chosen name on the ordinary ground or either column contains its entire assigned block. Indeed it must meet T+v for each assigned v, and avoids T.
2. **Every assigned block has size at most five, even for a name absent on both columns and the ordinary ground.** Take a facet containing T, for example T+a. The name is absent on this facet. By maximality it has an original member disjoint from the facet. That member avoids T, so contains every assigned v.

These are exactly the inputs to the [two-column block proof](two-hm.md#two-columns-with-a-name-lost-at-each-point) after the assignment step. For precision, if h names are unassigned and r blocks have size at least two, their union has size s = 3+h+r. On that union sites avoiding whole blocks use only free names. The cyclic order there bounds r by three. One block of size four or five leaves a column four-set with at most one available name. With at least two blocks the disjoint four-sets argument forces s at least nine. At nine the odd-cycle argument applies, at ten and eleven the paired cube applies, and above eleven the spare-column theorem applies since each block has size at most five. None of these steps requires that an assigned name actually occurs in the restricted system. There is no exceptional four-set here. Thus the proposed assignment is impossible. Some T+v uses only L and needs five names, as claimed.

In particular **all fifteen mark pairs have multiplicity at most one** as transversal pairs, since two colors with the same pair would be absent on every complementary extension. Every such color is in L by maximality. More generally all the consequences of the [complementary four-set test](Unit-Blocks.md#a-test-on-each-complementary-four-set) now hold without the assumption A = 6. Two core stars with marked centers and no four-mark exceptions are impossible, padding the omitted centers to a pair if necessary. A marked HM class therefore excludes every other such star in L. In particular it excludes a marked three-leaf star in L with only two exceptions.

## Six units in all twelve orders

The six-unit bound now improves to **u ≤ n − 13** in the preferred saving, and u ≤ n − 14 if there is no marked center. For the remaining case of a marked HM center x, take equality u = n − 12 in the earlier bound. Repetition is impossible by the witness argument. Only the following profiles remain by [the replay](six_witness.py) using the [projection accounting](Unit-Blocks.md#spending-the-same-room-only-once). At sixteen use the [moving-center bound](moving-hm.md#theorem) f at most one.

| Orders | j | d | a | c | Room at thirteen at most |
|---|---:|---:|---:|---:|---:|
| 25–27 | 4 | 4 | 1 | 0 | 36 |
| 26–27 | 5 | 3 | 1 | 1 | 32 |

All four remaining small classes must project at or below triangle size. Otherwise take one of cost three with the u HM classes and the five classes counted by d+a+c. At most four extra charge units fit. Even pricing each at two square losses gives at most 15+10+3+8 = 36, contradicting the sorted square bound. Thus the four small classes spend at least 32 extra, leaving less than nine. All five other classes have just two exceptions.

For any name of L other than the HM name, having only two exceptions at any center forces four common leaves. An ordinary center misses all six facets. At x one must serve, off x, every witness site for the four-sets D minus x,y as y varies, since the HM class misses each such site. At y distinct from x the two exceptions include D minus y and the witness for D minus x,y, so have four common points. Thus of the five two-exception classes only the one counted by a can be in L (a small class with two exceptions meeting in four points contains all pairs through its center and these four leaves, already above triangle size). Since L has five remaining names, all four unpriced classes are in L.

Remove the n − 13 ordinary HM centers and classes. On the seven surviving ordinary points the six one-mark columns must use the four remaining names outside L, except for at most fourteen lost incidences. Replace those four by stars at the chosen two-exception centers, allowing eight further losses. The resulting stars incur at least 24 losses on those columns. For an exact argument, sum the positive shortfall on every four-set and column directly over the possible center multisets as in the replay. This contradicts the allowance of 22.

## The marked HM branch at six units is impossible at 27

Take a block D supplied by the HM class at x. The six facets have equal exact palettes by exchange. We first prove the additional alternative

* at most two marked stars with three or four ordinary leaves and no marked leaves, or
* at most nine ordinary-centered stars with four or five leaves.

Indeed otherwise select three of the former and ten of the latter. All thirteen names lie outside L because each has a transversal pair meeting the ordinary ground. Delete ten ordinary points covering the ten ordinary centers, padding arbitrarily. Take three mark columns avoiding the three marked centers. There remain eleven ordinary points. At most five outside names are unselected.

On three columns of four-sets over eleven points one intersecting class serves at most 360 sites. In a cyclic ordering let d count starts where the four-window gets this name in at least two columns. If d is zero there are at most eleven uses. Otherwise all starts at offsets four through seven from these d starts are empty. This union has size at least min(11,d+3) since adding a consecutive offset grows a nonempty proper set by at least one. It misses the d starts, so d is at most four. Total uses are at most 11+2d−(d+3) ≤ 12. Average over cyclic orders to obtain 12 binom(11,4)/11 = 360.

Each selected ordinary star contributes at most eight sites since a surviving exception must contain four fixed leaves (one marked leaf permits eight choices and zero permits three). Each selected marked star contributes at most 3 times 8 = 24 since its exceptions contain an ordinary triple. Thus 5 times 360 + 10 times 8 + 3 times 24 = 1952 falls short of demand 1980. This proves the alternative.

### Certificate

Use case 2 of [the ledger](ORDER28.md#certificate-and-replay), at n = 27, with the [six designated names](Coexistence.md#capacity-on-the-upper-layers). All marked stars with marked leaves and all marked triangles belong to L, so there are zero undesignated names of these types. No mixed star centered in D and no triangle with exactly two marks can occur. The cap of 2421 on upper layers applies with the **pair surcharge** included in the two-mark price. Use actual absence in the cycle argument as [before](Coexistence.md#a-common-palette-and-the-ordinary-cycle). The six names force slack at most five, so trace cases zero through three suffice. Keep both alternatives for a four-ordinary-leaf marked class.

The witness theorem gives multiplicity at most one on every marked pair, so use only zero and one in the local pair minimum. It also bounds their aggregate by fifteen. Among the five remaining vertices after the forced pairs at x, there is at most one four-leaf marked star with all leaves marked. If present it leaves a complete graph on four vertices for all other pairs, allowing at most one three-leaf marked star since two such stars would share a pair. Without it there are at most three such three-leaf stars by edge count. Thus twice the four-leaf count plus the three-leaf count is at most three. The two-exception alternative for marked stars with one to three marked leaves and no ordinary leaves is impossible by the witness argument in the preceding section. Use the weaker total HM bound 15 and the exact marked HM count one.

The [integer table](six_unit.txt) starts each row with trace index, two edge endpoints, two excess endpoints, marked HM discount, core price, stray discount, pair-count discount, alternative (2 or 9), its discount, four-leaf discount and the discount for twice the four-leaf count plus the three-leaf count. Next come eight [tail prices](Coexistence.md), then the order-28 vector. Each upper bound subtracts the discount per counted class or incidence and its allowed total from the requirement. The core price adds once per designated class and six times to the requirement. Coordinate 98 prices the required marked HM copy. The [checker](check_six_unit.py) verifies 36 rows, minimum numerator 10124205, all edge counts through 120 and excess through 240. This eliminates the branch. Hence at 27 the preferred six-unit saving has **no marked HM center and no all-marked four-leaf star**, by [the choice lemma](ordinary-paths.md#a-choice-at-six-marks).

## Without a common palette

Two variants survive the loss of the common palette.

First, at six units and any four marks T with complement a,b, put I equal to the intersection of the two palettes at T+a and T+b. If I has at least six names then **some T+v uses only I**. Use the same assignment proof with all names outside I, padding the ordinary and two-column budget to N − 3 by unused names if needed. Every assigned name misses at least one of the two facets containing T, which supplies the size-five witness. In particular the extension has at least five names in that intersection. This is a local assertion even when the other four palettes are unrelated.

Second, take z unit marks and N = n − z ordinary points. Choose t columns among the marks. Retain m ordinary points, where N ≥ m ≥ 8 and 4t ≥ m. An individual intersecting color serves at most

    B = t binom(m−1,3)

sites on these columns. In a cyclic order take starts with two or more uses. If there are d positive such starts, their translates by the offsets 4 through m−4 are empty, at least d + m − 8 positions by consecutive expansion and disjointness. Thus d ≤ 4 and the number of uses is at most 8 + (t−2)d ≤ 4t. With no such start use m ≤ 4t. Average as above.

Choose any collection of colors with designated centers, at most N − m distinct ordinary centers and all marked centers outside the t columns. Delete ordinary points covering those centers and pad arbitrarily. One may also include arbitrary colors with no uses in these columns. For each chosen color F let g(F) bound its surviving column uses. Then

    sum over chosen F of (B − g(F)) ≤ (n − 9 + z − m/2) B.

This follows by counting demand on the retained sites. The center choices need not be distinct. Use zero for colors confined to members with at least two marks, one for HM colors, and max(t,m−3) for a common four-set. Indeed a four-set containing one chosen mark leaves m−3 choices, and an ordinary one leaves t. These are upper bounds even when the original center survives outside the columns.

For 16 ≤ n ≤ 27 and z = 6,7,8 this gives the following tests. In every test unused colors mean colors with no uses on the chosen columns, even before restriction. Count each name just once.

* If N ≥ 11 and N−11 ordinary-centered four- or five-leaf classes have been selected, **at most 2z−4 other colors** can be unused or have a common four-set of exceptions at a center outside any three columns and among the marks. Otherwise five names remain, costing 360 each, while the selected n+z−14 names contribute at most 8 each. The deficit before contributions is 180 and at most 168 can be supplied.
* If N ≥ 9 and N−9 such ordinary classes have been selected, **at most 2z−5 other colors** can be unused or have such a marked center outside any five columns. Otherwise four names remain, the gap is 140 and the selected n+z−13 names contribute at most 132. The same bound holds for any four columns if at least five selected names in the proposed contradiction cost at most one each. The gap is then 112 and the bill at most 107.

For example at 27 with six unit marks and at least twelve ordinary stars with four or five leaves, five of them HM, the four-column test permits at most seven further names of the indicated kinds. The two omitted marks can contain all marked four-leaf centers by [unit columns](unit-columns.md). This counts those classes jointly with all other names confined to two or more marks. No exchange or absence equality is needed for these tests.
