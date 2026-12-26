# Marked losses and higher uniformity

## Eight residual profiles at a deficiency

**[Paying down to two marks](Residual-Payments.md#larger-orders)**
excludes seven more profiles and forces $15\le l\le18$.
After `d3bb38e0d`, `residual_payments.py` leaves 212 of 10,690
patterns when $t=a+2$. Except for one repeated marked triple
all the short rows left are ordinary and disjoint from the
rest. [Intersecting palettes after deleting an ordinary point](Ordinary-Deletion.md#theorem)
works for a separate four-set beside a protected triple or
a separate triple beside four-sets. The replay also gives a
[second proof at eighteen](Residual-Payments.md#a-second-exclusion-at-fourteen)
by 699 matching certificates and 19 payments. Next handle
the two short ordinary rows together, and retain three marks
in the three profiles at $t=a+1$.

## Stahl at five through order eighteen

**[Every fold and arbitrary point weights at eighteen](Eighteen.md#theorem).**
In particular $\chi_6(KG(18,5))=28$,
$\chi_{11}(KG(18,5))=46$ and the ordinary marked price is $10+W$.
The [joint first-failure tests](five.md#theorems) are **fold 11
at price $3n-8$ for $19\le n\le25$**.

**[Fifteen remaining profiles](Eighteen.md#the-remaining-fifteen-profiles).**
After `48e0aae68` the [signed center calculation](Upper-25-Adaptive.md#the-sum-of-the-smallest-signed-counts)
leaves [27 profiles](Upper-25-Adaptive.md#replay) from 98 in
`upper25_adaptive.py`. The [majority theorem](Two-Column-Majority.md#paying-down-to-two-distinct-marks)
removes three. [Forcing large classes away from the marks](Upper-25-Unmarked.md#theorem)
removes seven more. At fourteen points the two remaining
lists are $23444,24444$. [Ordering the seven names](Upper-25-Fourteen-Pair-Triple.md#choosing-the-order)
lets us flip signs without meeting a term of the incoming cycle.
Thus $15\le l\le19$, $a=3,4$, $t=5,6$ and $t-a=1,2$.
Next retain three marks with five rows and four units, and
study the shorter rows when paying down to two units.

**[Order seventeen](Seventeen.md#theorem)** gives
$\chi_{11}(KG(17,5))=43$ and marked price $9+W$.
The [six-cube with two marked endpoints](Upper-25-Three-Columns.md#theorem)
retains three units of demand. Together with the [two-column
price](Upper-25-Two-Columns.md#theorem) it excludes all
[9,132 incidence patterns](Seventeen.md#exhaustion-at-thirteen)
at residual order thirteen. After `9e8f20313` the replays of
`upper25_three_columns.py` and `upper25_thirteen.py` gave
371,908 checked additions in four cases and 7,529 plus 1,603
matching certificates. Hence singleton deletion leaves
$l\ge14$ at every four-only deficiency.

The [payment argument](Upper-25-Adaptive.md#which-payments-are-forced)
reserves four prescriptions and assigns the rest to points.
Signed counts force payments by specified unprescribed names even
when a small restriction alone falls short. Return to the original
ground and hide their exceptions on one cycle.

For larger grounds, [two units with four overlapping rows](Upper-25-Two-Marks.md#theorem)
still require $l-6$ names under a six-set condition. The proof
[delays the use of certain points](Upper-25-Two-Marks.md#a-positive-facet)
to prevent a full list of positive names. Next classify the
possible partial payments at $t=a+2$ and compare them with this
theorem. [A prescribed pair](Upper-25-Short-Row.md#theorem)
can now replace one four-set for distinct marks.

**[Three marks with four prescribed four-sets](Upper-25-Three-Marks.md#theorem)**
retain the full price under local palette and incidence conditions.
After `cdc71628f` the [contraction on the row symbols](Upper-25-Three-Marks.md#two-singletons-outside-the-rows)
keeps the ordinary names in every term unchanged. The
[last dimension](Upper-25-Three-Marks.md#completion) can equal
the dimension of the ground sphere. [Ordinary palette growth](Upper-25-Palette-Growth.md#theorem)
supplies the [two bounds at orders 17 through 21](Upper-25-Three-Marks.md#a-range-with-automatic-palette-bounds)
with disjoint projections of size at least two. After `aa9d8e1d4`
the replays `upper25_palette_growth.py` and `upper25_palette_example.py`
checked the degree cases and the [failure of the singleton inference](Upper-25-Palette-Example.md)
on eleven ordinary points. Next exploit the prescribed incidence
degrees and the mixed sites in the small cases.

## Two marks and arbitrarily many four-sets

[The full price for two distinct marks](Two-Column-Majority.md#theorem)
survives omission of all sites containing a prescribed four-set
when the rows are disjoint off the marks. Three ordinary colors
concentrated on majorities of a single five-set can be merged,
[retaining one sign](Two-Column-Majority.md#three-names-cannot-be-merged-on-ordinary-sites)
to compare the original lists. After `a9b643965`, this and
[local payment at two marks](Two-Column-Majority.md#paying-down-to-two-distinct-marks)
give **$l\le3a+7$ in all cases and $a\ge3$**. Next allow shorter
unpaid rows and retain three marks when $t=a+1$.

## One mark in every rank

[One alternating subsequence](Alternating-Window.md#theorem)
gives the full one-mark price $n-2k+3$ on $n\ge2k$ points even
if ordinary sites must avoid three consecutive points and the
marked sites use only nonconsecutive ordinary points. A
[second version](Alternating-Window.md#a-forbidden-first-pair-instead)
allows a forbidden first pair beside runs of four.

At rank five [ordering the rows](Opposite-Intervals.md#ordering-the-rows)
and the [three triples through a common point](Alternating-Window.md#three-triples-through-a-common-point)
force a pair whenever $t=a+3$. After `0e9ea23cb`, the replay
`opposite_intervals.py` gives 121 numerical profiles after the
center, stable, shortfall and order tests, then 110. Next control
the remaining pair rows and keep two columns when $t=a+2$.

[Intersecting the palettes over deletions](Upper-25-Two-Pairs.md#theorem)
prices a single mark in the presence of two ordinary forbidden
pairs beside four-sets. A different proof for [a pair and a
triple](Upper-25-Pair-Triple.md#a-pair-beside-an-ordinary-triple)
modifies the final alternating count by a coboundary. Consequently
[$t=a+3$ requires $l\le3a+7$](Upper-25-Shortfall.md#four-shortfall-units).
Allowing [a third block or two touching pairs](Upper-25-Two-Pairs.md#a-third-block)
improves this to [$l\le3a+6$ at $l\ge14$](Upper-25-Shortfall.md#five-shortfall-units).

[Assigning ordinary names in order](Upper-25-Center-Restriction.md#compatibility-between-prefixes)
forces the number of unpaid units and the size of the retained
ground to follow one sequence. After `5b47f1321` the replay
`upper25_center_restriction.py` excludes 18 of 193 profiles
before imposing $l\ge14$ or the new shortfall bounds. Next use
the actual prescription intersections at the surviving profiles.

## One mark after paying overlapping prescriptions

[Stopping the signed count early](One-Column-Blocks.md#the-signed-count-can-stop-early)
prices one mark from order twelve on, allowing arbitrarily many
disjoint pairs as marked traces when the ordinary blocks have
size four. The [local payments](One-Column-Blocks.md#paying-locally-at-every-point)
give $l\le3a+10$ when $t=a+3$. One intersecting name also
[absorbs the exceptional triangle](One-Column-Blocks.md#a-triangle-costs-one-extra-name).
After `d6fb7f746`, the replay `python3 -B opposite_surplus.py`
leaves 218 numerical profiles from the 339 in the quartic budget.
The largest group has $t=a+3$ and $z=l-8$. For several
ordinary triples use [seven alternating points](Upper-25-Alternating.md#theorem).

## Stahl at five through order sixteen

**[All folds and arbitrary marks hold at sixteen](Five-Lift-Parity.md#theorem).**
In particular $\chi_6(KG(16,5))=24$ and ordinary demand with
weights of sum $W$ costs $8+W$.

The [unit and center reductions](Distinct-Leaf-Centers.md#result)
leave five marks. The [joint conflict bound](Exterior-Spectrum.md#theorem)
forces an [eleven-point overlap](Five-Lift.md#theorem) with an
unmarked column. [Comparing weighted completions](Five-Lift-Faces.md#the-comparison-signs)
leaves an odd number of pair errors for **every** orientation of
the final comparisons. [Separating the ordered lists](Five-Lift-Parity.md#keeping-the-ordered-lists)
and reversing one comparison at a time force even parity. After
`60675428d` the final replay `python3 -B five_lift_parity.py` and an
independent linear functional check agreed on all 3,372 patterns.

[Direct activity on eleven points](Five-Lift-Direct.md#theorem)
now proves the same exclusion with arbitrary weights and arbitrarily
many outside points when $X$ has an unmarked column. It replaces
the singleton test for this step by an odd cycle and a count of
the admissible completions of a triple. The order-sixteen proof
is integrated at `cfec19500`.

**[Every remaining first failure needs at least four nonsingleton
cores at a four-only deficiency](Upper-25-Three-Rows.md#theorem).**
Such a deficiency [exists at every weight](Upper-25-Five.md#theorem).
On the eleven points, a column of weight one permits
[three orders of the first pairs](Five-Lift-Marked.md#choosing-the-middle-pair).
The last [44 partitions](Five-Lift-Cover.md#the-linear-check)
require one active four-set to meet each of two disjoint triples
twice. Testing this separately for every possible four-set leaves
none. After `63630cf4d` the replays `five_lift_marked.py` and
`five_lift_cover.py` gave 3,802, then 44, then zero. For the
ten-point tests use `Five-Lift.py --upper`.

**[The eleven-point exclusion works for arbitrary weights](Five-Lift-Cover.md#theorem).**
Given the active four-set to test, choose the two extremes
of the first-column order to force both covers. After `dd1852c59`
the full replay `five_lift_cover.py --all` eliminated all 5,525
partitions in at most three rounds. Next exclude the
[residual weights through six](Upper-25-Quartic-Budget.md#result)
by using the incidence condition after singleton deletion.

**[The eleven-point profile is impossible for arbitrary weights](Eleven-All-Weights.md#theorem)**,
including four marked columns and any number of outside points.
Order the first columns using the multiplicity of the four lists
at the doubled point. [Reading the opposite signs](Eleven-All-Weights.md#which-signs-can-reach-a-private-pair)
then forces more than four records. After `63630cf4d` the check
`python3 -B eleven_all_weights.py` passed all 120 triple choices
and the four-record test.

After [singleton deletion with four or more cores](Upper-25-Quartic.md#result)
the remaining order is at least thirteen and the mass at least
two. [A weakened demand on one facet](Upper-25-Square.md#a-matching-with-a-marked-pair)
of a six-cube still needs six names. The replay of
`upper25_square.py` checked 81,705 additions. At fourteen and
fifteen points the [positive simplex](Upper-25-One-Column.md#the-positive-simplex)
handles an ordinary triple as well as a marked one.
[Two units on thirteen- and fourteen-cycles](Upper-25-Quartic-Budget.md#two-units-on-thirteen--and-fourteen-cycles)
and [three on thirteen- and fifteen-cycles](Upper-25-Quartic-Budget.md#three-units-on-thirteen--and-fifteen-cycles)
remove 42 numerical profiles. After `b4439c9c1` the four
`upper25_stable_budget.py` replays and `upper25_quartic_budget.py`
give 305 remaining profiles before the overlap tests.

[Keeping only the last alternating length](Upper-25-Alternating.md#general-rank)
proves the full price with one mark in **every rank $k\ge3$**
at orders $n\ge2k+2$, allowing disjoint ordinary forbidden triples
and marked pair traces. [Applying this after each partial payment](Upper-25-Shortfall.md#theorem)
forces $l\le3a+9$ and a failure of Hall's condition when $t=a+3$.
Test these restrictions against the actual incidences.

**[Paying units before counting overlaps](Upper-25-Overlap.md#result)
forces $t\le a+3$**, where $t$ counts nonsingleton prescriptions
and $a$ is the residual weight. This uses the [one-column theorem
for disjoint blocks](Upper-25-One-Column.md#theorem) at arbitrary
orders and removes 115 of the 347 rows before the stable price
tests. On thirteen points, [the five-cube palette alternative](Upper-25-Two-Columns.md#the-palette-alternative)
retains the full price with **two marks of arbitrary weight**
even after forbidding five ordinary pairs and two pairs through
one more point. After `1b973a16e` the `upper25_overlap.py` and
`upper25_two_columns.py` replays passed, the latter with 35,970
checked additions. The [matching argument](Seventeen.md#exhaustion-at-thirteen)
applies these prices to all the actual incidence patterns at thirteen.

A [second proof at sixteen](Sixteen.md#theorem) uses the
[two-facet degree](Eleven-Parity.md#reading-a-critical-pair).
Admit just the actual tips of each row. At a private pair both
ends must be tips of both other rows. The [two negative completions](Sixteen.md#the-four-private-points-in-the-third-row)
then cancel for each fixed comparison. After `cecd65458`
the optional check `python3 -B sixteen_row_cones.py` leaves zero
odd coefficients in 1,368 cases. Replays of both Five-Lift
SAT checks, the unit and distinct-center tests and the exterior
spectrum passed, with maximum 111 in the last test.

## Earlier checkpoints

**[An odd obstruction in the four-point row at sixteen](Eleven-Parity.md#two-triangles-and-one-graph-on-four-points).**
After `b3556331f` the signed proof uses
[a two-facet degree](Eleven-Parity.md#reading-a-critical-pair)
to recover exact palettes despite the spare name and
[compares unions of first columns](Eleven-Parity.md#comparing-columns-and-triples)
at two triples. Two private triangles can be excluded by ordering
these unions. The [ordered-list projection](Five-Lift-Parity.md#twelve-directed-entries)
of the parallel proof at `083ac21d6` controls the additional chain at $(xd,y)$
when $x,y$ lie in the third row by tracking each comparison separately.

**[Every weight requires a four-only deficiency](Upper-25-Five.md#theorem)**
at orders 17–25. The new five-unit calculation tests both arms of
the same cross-intersecting pair and supplies at least six such
deficiencies. Two survive even after admitting all four-extension
choices in several more types. Replays after `bfa5f371c` are
`upper25_five.py` and `eleven_large_assignments.py --spectrum`.
An [independent comparison of neighboring profiles](Eleven-Large-Assignments.md#comparing-two-bad-four-sets)
uses the agreement of the actual row names. Next exclude the
eleven-point support by its signed comparisons and classify all
four-only profiles on the larger grounds.

**[Six](Upper-25-Six.md#theorem) and [seven](Upper-25-Seven.md#theorem)
also force an overlap with no five-extension choice** at 17–25.
In particular the three-center obstruction at six marks applies
throughout the interval. At seven, first carry the original
conflicts into every projection, then price the excess where two
marked centers meet. After `996a8e18a` the integer replays
`upper25_six.py` and `upper25_seven.py` left zero placements
and five rows with at most 65 units of room respectively. The
last rows require at least 81. Next price the remaining mass five
and classify the possible opposite cores in larger orders.

**[Splitting the rank of a link](Upper-25-Balance.md#theorem)**
forces four-only deficiencies at every mass from eight through ten
and at seven without marked Hilton–Milner classes. A rank budget
passes to a projected deletion and link *additively*, so a degree
ceiling sharpens the colex bound. The [large assignment count at sixteen](Eleven-Large-Assignments.md#joint-counts)
excludes all three-excess cases. Test the remaining eleven-point
profiles by comparing signed faces of sizes four and three.
After `bef8bc1f7` the replays `upper25_balance.py` and
`eleven_large_assignments.py` give $120,121,95,87$ and the five
fixed-edge majorities respectively.

**[At least 25 eleven-point profiles at sixteen](Five-Lift-Skip.md#theorem).**
The matching test forces at least six small classes. At least
19 of these profiles have every large absent class centered in $X$.
Compare the singleton exceptions at *different* profiles of the
same class, and the ordinary palettes at $v$ and on $P$.
Across orders 17–25 [the projected mass test](Upper-25-Mass.md#theorem)
forces four-only deficiencies at masses nine and ten and in most
cases at eight. After `8378d09b2` both the C++ matching test
and `upper25_mass.py` were replayed. The latter gives upper bounds
$121,111,106,106,76,38$ on the six conflict totals.

**[At least fifteen copies of the last overlap are compulsory](Exterior-Spectrum.md#theorem).**
All five-extension records plus the four-extension records
of classes larger than 936 cost [at most 111 deletions](Exterior-Spectrum.md#the-joint-computation),
below the rank-four requirement of 126. Thus **excluding the
eleven-point profile with three small row classes finishes sixteen**.
The [singleton witnesses](Five-Lift-Witness.md#theorem) there use
four points of the support and one point of the deficient four-set.
Apply these constraints simultaneously. Replays after `6783a7995`
are `python3 -B exterior_spectrum.py` and the capped python-sat test
`Five-Lift-Witness.py`. The [almost transversal pair bound](Upper-25-Thin.md#theorem)
and [five-debt selection](Five-Unit-Selection.md#result) give further
independent exclusions. Run `python3 -B five_unit_selection.py`.

**[Every class at sixteen has size at least 547](Exterior-Links.md#a-lower-bound-from-all-projections)**
in the sole five-unit case left after `5278d8d7e`. With only
five-extension choices the [costly class](Exterior-Links.md#what-a-single-repair-must-cost)
has **no transversal pair**, by [two simultaneous size bounds](Upper-25-Tradeoff.md#theorem).
In arbitrary rank the [original conflict cost bounds every restricted link](Exterior-Links.md#a-link-bound-in-arbitrary-rank).
Price these maxima jointly and look for the additional obstruction in
the absence of a transversal pair. Run `python3 -B upper25_tradeoff.py`
and `python3 -B exterior_links.py`.

**At sixteen only five unit marks remain.** After `2e274b2c2`,
the [last selection test](Distinct-Leaf-Centers.md#matching-two-further-excesses)
checks 7,886 systems at four unpaid marks. Thus [three distinct
marked centers](Distinct-Leaf-Centers.md#result) are forced at six
units and [forbidden](Three-Pencils.md#theorem). Combined with
[the seven-unit theorem](Lower-Seven.md#theorem), the sole remaining
test here is whether **twelve** intersecting families can supply
$1+|S\cap T|$ for every five-set $S$ with $|T|=5$. The desired price
is thirteen. Run `distinct_leaf_centers.py --selection 7 8 9` under
the shared cap. At five units try the extension conflict cost for
families without transversal pairs and the remaining eleven-point
overlap.

**[Exterior rank bounds the vertex cover number](Upper-25-Exterior.md#the-rank-bound)** in every rank $k$ for conflicts among $(k-1)$-sets
having all extensions or exactly $k$ extensions. It suffices to use
the products *off any specified point*. The matrix estimate uses
scaling and absence of four-cycles. The next test is to use these
independent products to bound the size of the same family on every
restriction. Since `305c5c3b3` the [projection rule](Five-Lift-Eleven.md#theorem)
also survives **arbitrary independent trimming**. The relaxed
[three-name replay](Five-Lift.md#the-finite-test) checks 169,021 additions.

After `437fb503a`, at five units the [joint projections](Distinct-Leaf-Centers.md#five-units-with-three-excesses-and-one-ordinary-assignment)
exclude seven small classes with three excesses and
[several placements with two ordinary excesses](Distinct-Leaf-Centers.md#five-units-with-two-ordinary-excesses).
Replay `python3 -B distinct_leaf_centers.py --five`. In the last
eleven-point overlap [each matched projection keeping the doubled point uses
all four empty-core names](Five-Lift-Eleven.md#theorem). Test these
projections jointly. For the five-extension alternative, use the unique
disjoint witnesses to bound the size of a class with many conflicting
repairs.

**[Three distinct four-leaf centers are impossible](Three-Pencils.md#theorem)**
with six unit marks at every order $n\ge16$. A repair need only
remove one copy of a repeated loss. In the final parity step
[a surviving cycle would realize every pattern in the bases](Three-Pencils.md#why-a-missing-sign-pattern-suffices).
This forces exactly the overlap that permits the repair. At sixteen
[the joint deletion bills](Distinct-Leaf-Centers.md#result) force
three such centers throughout the range of five to nine small classes. The
[all-marked leaf case](ordinary-paths.md#a-choice-at-six-marks)
is excluded by [the marked HM theorem](Lower-Six-Block.md#theorem).
The last five placements fall to the [seven choices at four unpaid marks](Distinct-Leaf-Centers.md#matching-two-further-excesses). Run `python3 -B three_pencils.py` and
`python3 -B distinct_leaf_centers.py`. The longer selection replays
are in the latter note.

After `0c56f8e7b`, [four or five extensions](Upper-25-Deficient.md#theorem)
are forced at **each** deficient four-set throughout orders 16–25.
The [cycle test](Upper-25-Deficient.md#cycle-tests-above-twelve)
handles compulsory pairs with repetitions. Test whether a single
four-row can survive. Run `upper25_deficient.py` under the shared cap.

**[At least 126 distinct deficient four-sets at every remaining order](Upper-25-Cores.md#theorem).**
Starting from `b50c88628`, the [two successive deletions](Upper-25-Cores.md#the-first-deletion)
give $c(X)\ge |X|+e(X)-4$ for every $|X|\le5$ in a minimum-mass
first failure at orders 16–25. At 25 [five marks with a double](Upper-25-Rainbow.md#theorem)
are excluded as well, leaving at least six marked points. At sixteen,
if a deficient four-set has no five-extension repair,
[the opposite palettes on a five-cube](Five-Lift.md#theorem) leave
only three four-rows with **one overlap** on eleven points.
Test this overlap and then force consistency among the five-extension
repairs. Run `python3 -B upper25_cores.py` and, with python-sat
1.9.dev27 under the shared cap, `upper25_double.py` and `Five-Lift.py`.

[Read the 26 December handoff essay](Common-Realization-Handoff.md) for the current frontier,
the critique of separate local counts and the [failed weighted parity
identity](Common-Realization-Handoff.md#the-first-failed-parity-identity).
The [working guide](HANDOFF.md) gives the proof history and replays.

[Wild bets for a breakthrough](Common-Realization-Handoff.md#wild-bets-for-a-breakthrough)
includes the [uniform completion audit](Trace-Completion.md#results-and-scope)
at `5039283ec` and the first reductions at `e8c049163`. The companion proves [one integer
test for all folds](Star-Quotient.md#one-optimization-for-every-fold-in-a-residue),
[reconstruction from pairs or a modular relation](Star-Quotient.md#a-pair-record-either-identifies-the-palette-or-leaves-a-modular-relation)
and [local descent on every small ground](Star-Quotient.md#a-local-descent-in-every-rank).
At sixteen try to reconcile the [27 losses per ordinary pair](Star-Quotient.md#the-first-failure-of-agreement-at-sixteen)
with one set of names across neighboring ten-sets. Only five
units remain open at sixteen. For the unmarked second saving, the [support
threshold](Star-Quotient.md#a-support-threshold-for-the-second-saving)
gives 252 through fourteen and 243 thereafter when the total size
of the supporting rules is at most the ground size. Run `python3 -B support_loss.py`.

The [six-trace counterexample](Common-Realization-Handoff.md#six-traces-that-defeat-the-direct-transfer)
passes aggregate capacity and defeats the direct paired-defect
inequality. Run `python3 -B defect_example.py`. The [denominator
target](Common-Realization-Handoff.md#aim-for-the-sharp-leading-constant-in-denominator-growth)
asks how close the Walsh construction can come to one vertex
per count. The restricted loss and rank bounds are at `36d1a6205`.

**[At most four names common to the six facets](Lower-Six-Columns.md#theorem).**
Six units require at least three marked four-leaf assignments and
at least nine colors on one-mark sites. Even with slack, five
colors on three columns leave [at least 54 missing incidences](Lower-Six-Columns.md#three-columns-against-five-colors).
Run `python3 -B lower16_six_columns.py`.

**[No marked Hilton–Milner center at sixteen](Lower-Six-Block.md#theorem).**
With six units a diagonal on four mark columns forces nearly all
eligible exterior classes to have an ordinary center available.
[Selection with one possible debt per triangle](Lower-Six-Block.md#selection-with-only-one-possible-debt-per-triangle)
excludes the entire marked HM branch. Run `python3 -B lower16_six_block.py`.
Both five and six units remain open. At six there is now no
marked four-leaf class with all four leaves marked either.

**[Only five or six units at sixteen](Lower-Seven.md#theorem).**
After the [fold-six reduction](Lower-Units.md#theorem), the
[repeated-point argument](Lower-Seven.md#two-columns-with-a-repeated-point)
preserves the six common names in the presence of a seventh mark.
This excludes all seven-unit profiles by [three columns on ten points](Lower-Seven.md#three-columns-on-ten-points).
Run `python3 -B lower16_unit_profiles.py` and `python3 -B lower16_block.py`.
At five units every large class reserved at a mark has at most three
common points in its exceptions.

This continuation keeps the new proofs separate from the audit of the earlier [size-four manuscript](../stahl-four/README.md).

* [Saving three or more names](Multiple-Loss.md#theorem) now has an exact answer at rank four with arbitrary weights. From nine points the third saving costs **126**, from ten the fourth costs **210**. [The general capacity test](Multiple-Loss.md#one-capacity-test-in-every-rank) works from the second saving at rank three and the fifteenth at rank five. At rank five, five disjoint triangle majorities beat the star construction for two savings.
* [Correction to the marked reduction](radius-core.md#residue-three). Extra marked demand cannot be charged to an all-point independent-set test that omits forced payments. The [two-saving proof](two-savings.md#at-most-three-exceptions-survive) uses the third saving instead and still gives **70**. The revised one-saving proof covers [four or more units](center-loss.md#restricting-the-other-classes) and [three](three-loss.md#what-survives-deletion). The [marked audit](Marked-Radius-Audit.md#original-and-retained-orders) finishes masses one and two through the corrected cutoffs, with 47 and 15 ordinary graph tests. This restores [27](distance.md#theorem) for every choice of weights. Run `leancap-run bash replay-marked-radius.sh`.
* [The exact cost of saving one color on four-sets](distance.md#theorem) is **35 at eight points, 30 at nine and 27 from ten onwards** for fold $4q-3$ with arbitrary marks. The price at every rank-four fold survives **26 arbitrary incidence losses**. [The leading coefficient at residue three](distance.md#consequences-in-higher-ranks) is 27 in every higher rank, measured in units of $\binom n{k-4}$. The proof uses exhaustive computations and has not been formalized in Lean. [Replay all four stages](distance.md#replay) with `leancap-run bash replay-distance.sh`.
* [Five arbitrary missing incidences](four.md#theorem) gives a shorter proof of the full affine price without SAT. Its [two-name descent](four.md#reduction) transfers the sharp base-one bound to every fold. Run `python3 four.py` and compare [four.txt](four.txt).
* The main open question is the last residue at rank five. At rank four it remains to determine the sharp distance at the other three residues at each finite order.

## Matching restrictions in all ranks

On $2k+2$ points with any $k\ge2$, keep only the $k$-sets
choosing at most one point per pair of a perfect matching.
[Two weighted pairs](two-weighted-pairs.md#theorem) permit arbitrary
weights on those four endpoints. The price at demand $d+e(S)$ is
$W+2d+2$ for $1\le d\le k$ and at least this for all positive $d$.
The result holds on the whole ground with **any four marked points**.
The [two square counts](two-weighted-pairs.md#two-square-counts-on-a-cube)
force the winding obstructions of two moving palettes to meet.
In fact [simultaneous collisions in trees](sparse-directions.md#simultaneous-collisions)
give the price for weights on any $t$ matching pairs if $t\le 2d$,
if $t=2d+1$ with $d\ge2$, or if
$\lceil t/2\rceil+2\sqrt{\lfloor t/2\rfloor}\le2d+1$.
The [rectangle bound](sparse-directions.md#two-paid-paths-in-a-rectangle)
can work even earlier. For instance $d=4$ permits ten pairs in any
rank big enough to have ten pairs.

For **arbitrary support**, [two directions at a time](paired-steps.md#theorem)
prove the same lower bound whenever $k\le4d+1$. In particular this
gives a short proof [through rank five](matching-cube.md#theorem).
[Centering derivatives on random faces](face-centering.md#theorem)
works whenever $2d+1\ge11(k+1)^{2/3}$. At $1\le d\le k$ these are
exact prices on the matching restriction and the full ground. They
also give all higher folds with this residue by adding uniform marks.
A [path with at most one change of sign](monochromatic-steps.md#theorem)
proves the same price **for every fold through rank seven**.
[The route question](monochromatic-steps.md#a-path-problem) asks
for a monochromatic path using $k$ distinct directions on the
$(k+1)$-cube with one antipodally chosen diagonal per alternating
square. A positive answer would cover all ranks for arbitrary marks.
Run `leancap-run python3 -B monochromatic_steps.py` with python-sat
1.9.dev27. At base demand one, rank eight remains open.
The [random face inequality](face-centering.md#the-inequality-on-signs)
instead bounds the cost of variation, with an error that grows with
dimension.

## Five-subsets

[Saving two names on five-sets](Second-Five.md#theorem) costs
at least six missing payments with arbitrary weights on at most
four points, and with all weights through order thirteen. The
[facet count at signed singletons](Second-Five.md#counting-facets-at-singleton-faces)
works even when the dimensions tie. [Deleting points and classes](Second-Five.md#simultaneous-deletion)
bounds the number of surviving short lists without an intersection
hypothesis.

The [joint reduction](five.md#theorems) and [order eighteen](Eighteen.md#theorem)
leave **fold 11 at 19–25**. [Order 26 cannot be the first
failure](Upper-26.md#statement-and-notation). Share the triangle
count as well as the degree bounds across all the restrictions,
and keep [the cost of an edge lost on restriction](Upper-26.md#the-cost-of-exposed-endpoints).
The [opposite-ground argument](Upper-26.md#at-most-eight-lists)
leaves at most eight lists after restoring lost classes, for any
first failure from 22 with at most ten marks. All 4,880
[integer prices](Upper-26.md#replay) pass. Run
`leancap-run bash replay-order26.sh`.

[Order 27 cannot be the first
failure](Upper-Layers.md#result-and-hypotheses). Keeping the same
degree tails and star centers across all marks and pairs accounts
for the [extra payments at exposed endpoints](Upper-Layers.md#counting-exposed-endpoints).
All 3,014 [price certificates](Upper-Layers.md#replay) have positive
integer margins. Run `leancap-run bash replay-order27.sh`.

For [classes with no transversal pair](Upper-Triples.md#two-size-tests)
use the short-list alternatives before pricing the other classes.
At 26 a class outside both short formats is bounded by 3,320 in
this case. With just one pair the [sharp two-link bound](Upper-Triples.md#four-members-on-each-side)
allows at most 2,198 members off its forced sites when both links
have at least four members. The link theorem works from 16 link
points. With [both short formats excluded](Upper-Hard.md#theorem)
the extra allowance at one pair drops to 1,961 at 26. This uses
a count of missing pair transversals of a four-row sample.
Run `python3 -B upper_triples.py`, `python3 -B upper_four.py` and
`python3 -B upper_hard.py`.

At 26 with six unit marks the [joint tests after erasure](Upper-Erasure.md#theorem)
exclude a marked center with four ordinary leaves or three marked
leaves and one ordinary leaf. The tests even tolerate a whole
missing column and three additional contacts. For the [mixed
traces](Upper-Erasure.md#a-damaged-trace-mixing-slots-and-outside-points)
omit an outside point chosen according to the damage.
Run the three scripts at the end of the proof.

At sixteen [mass eight is excluded](Lower-Mass-Eight.md#theorem),
so only **five through seven** remain. The [last budget](Lower-Mass-Eight.md#the-last-budget)
leaves room for 26 extra incidences, less than the 27 needed to lengthen
one large list. Use the [trace audit](trace-audit/README.md) for
the projection and simultaneous selection checks. The earlier
bound of eight follows from the [ten-unit](Sixteen-Triangles.md) and
[mass-nine](Opposite-Repairs.md#mass-nine-is-impossible-at-sixteen)
exclusions. The latter uses [a joint choice of centers](Opposite-Repairs.md#choosing-the-traces-together)
before invoking the disjoint-pair matching tables. Choosing the
triangles in arbitrary order fails. Run `python3 -B trace_selection.py`.
Across **16–26**, [at least four classes](Opposite-Eight.md#theorem)
have no center with at most four exceptions or with all but one
exception through a fixed four-set. This implies four classes of
at most triangle size. [Eight lists](Opposite-Eight.md#the-eight-list-obstruction)
can defeat the matching test. The [opposite ground](Opposite-Eight.md#fifty-six-exceptional-payments)
forces 56 exceptional payments by the other classes, which cost too
much on the original ground. Run `python3 -B opposite_eight.py`.
At sixteen [at least five classes have size at most 936](Lower-Five.md#theorem).
The [size gap](Lower-Five.md#the-size-gap) finds a center in any
intersecting family of at least 830 members whose exceptions number
at most 22 or all but two contain a fixed pair. A [cycle through
two triples and seven four-sets](Lower-Five.md#nine-prescriptions-on-thirteen-points)
excludes the last placements. Run `python3 -B lower16_five.py`.

[An unpaid unit at sixteen](Lower-Paid.md#theorem) is necessary for
**every** assignment of maximum-degree centers to the classes larger
than 936. With five small classes exactly three distinct centers have
an extra assignment and just one unit lacks an assignment. See the
[two size tests](Lower-Paid.md#two-more-size-tests) at 840 and 854
members and run `leancap-run python3 -B lower16_paid.py`.

At sixteen [forced colors on shorter traces](Lower-Cores.md#theorem)
give $c(X)\ge |X|+e(X)-4$ for every triple and four-set with arbitrary
weights, where $c(X)$ counts classes meeting $X$ in every member.
In a minimum-mass first failure the bound holds at all sizes through five.
[At least 126 four-sets](Lower-Deficient.md#theorem) attain equality
in the lower bound for maximal classes. Each forces a core of
size four or five on the complementary twelve. In a first failure
at sixteen each gives [a five-extension choice or at least two
four-extension choices](Lower-Options.md#theorem). Without a five
[only $344,444$ remain](Lower-Active.md#theorem). There are at
least ten positive entries and three empty cores, possibly four
for $444$. The [assignment of incidences](Lower-Active.md#assigning-just-the-necessary-incidences)
trims the three rows to total size $8+z$ and gives a direct matching
proof whenever the positive support is small. [Signed faces with one
symbol for each forbidden row](Lower-High.md#theorem) exclude
disjoint trimmed rows of sizes 344 and 444, even with arbitrary
weights. Hence in the absence of a five the positive support is
ten, or eleven with one double entry and four empty cores.
The [shorter traces](Lower-High.md#recovering-shorter-traces)
need their own activity witnesses.

Also [at least two nonempty restrictions have empty
core](Lower-Surplus.md#theorem), even without maximality or
weight bounds. The [three-block matching](Lower-Three-Blocks.md#theorem)
and [a submodular count](Lower-Single-Empty.md#theorem) reduce
a single empty core to just two larger cores. The [two
four-blocks](Lower-Two-Fours.md#theorem) and [three plus
five](Lower-Three-Five.md#theorem) exclude eight positive entries
by shifting colors from neighboring sites. The [four-cube
test](Lower-Surplus.md#the-four-cube-check) excludes nine.
Run `leancap-run python3 -B lower16_surplus.py`.
With two larger cores [at least nine entries are positive](Lower-Two-Eight.md#theorem)
for all weights. A [negative entry](Lower-Negative.md#disjoint-cores)
is impossible under the first-failure weight bounds. On free triples,
odd walks propagate complementary palettes to exclude one choice of
labels. Other choices reduce to the weighted four-column test. Run
`leancap-run python3 -B lower16_negative.py` with python-sat 1.9.dev27.
With three larger and two empty cores, [four columns on the
sign changes](Lower-Split.md#theorem) force at most nine positive
entries. The sign test works for weights bounded by $2,1,1,1$ in
some order without witnesses at the missing pairs. Run
`leancap-run python3 -B lower16_split.py` with python-sat 1.9.dev27.
[Four weighted points outside a path](Lower-Path.md#theorem) also
force the full price on twelve points after discarding every site
using adjacent points of the eight-point path. This requires
the [maximal triples](Lower-Path.md#using-the-path) as well as
five four-point traces. Run `leancap-run python3 -B lower16_path.py`
with the same dependency and `python3 -B lower16_cores.py`.
[Four lists on the complementary twelve](Lower-Four-Lists.md#theorem)
cannot all be short, concentrate on a triple up to two exceptions, or
lie on prescribed disjoint pairs avoiding the triples. [Any four
nonempty restrictions](Lower-Four-Lists.md#consequences-for-short-lists-and-centers)
include one of size at least 21.

At sixteen [some class has at most 799 members and at most two
transversal pairs](Lower-Spread.md#theorem). Record the four-sets with
at least four extensions in each class. Erasing enough traces to make each record intersecting costs at least
[126 erasures](Lower-Extension.md#theorem). A class of size 830 or
more costs at most twelve, and a [maximal class of size 800 or more](Lower-Eight-Hundred.md#theorem)
at most thirteen. One smaller family must have
[at least eight disjointness edges with distinct endpoints](Lower-Spread.md#pairs-of-traces).
This holds under [any single choice of repair](Lower-Nine.md#choosing-a-single-repair)
at each deficient trace. With five extensions only, the [permutation
bound](Lower-Nine.md#permutation-bound) costs at most 70 deletions
in every order, dropping to 35 for one transversal pair and 15 for two.
Run `python3 -B lower16_extension.py` and
[the integer shadow tests](Lower-Eight-Hundred.md#from-58-exceptions-to-a-common-pair).

For **six unit marks** the [lower-layer theorem](Lower-Six.md#four-residual-names-are-impossible-too)
forces full degree-three decoding at every remaining order. Use a
minimum-order, minimum-mass failure and the preferred saving at 27.
With maximal classes, [deleting any four names](Verification-December26.md#any-four-names-cost-at-least-222-lower-incidences)
leaves at least **222** missing incidences on sites with at most two
marks. The [sharp local bound is 360 on the two-mark layer alone](Diagonal-Loss.md#the-pair-layer-of-a-five-set-saving)
for nine intersecting families on six marks and ten ordinary points.
Equality requires whole marked stars, so a first failure at sixteen
loses at least **361** on that layer. [All savings on weighted pairs](Diagonal-Loss.md#all-savings-on-pairs)
transfer exactly to products admitting a diagonal. [Changing one site at a time](Diagonal-Loss.md#carrying-equality-through-the-product)
transports the actual color names, with a zero-loss exception at
the exact alphabet threshold. Run `python3 -B diagonal_loss.py`.
These constraints still allow the logical possibility of an entire
decoded record meeting the demands. The [facet intersection theorem](Facet-Overlap.md#the-entire-four-mark-layer-is-forced)
restricts that same record before trimming.

[Full coverage and stronger complementary ceilings](Pooled-Links.md#a-simultaneous-barrier-with-full-coverage) still permit at least $\binom{n-5}3$ losses for every ordinary triple at one name above the saving budget. [The nonstar comparison](Pooled-Links.md#what-the-nonstar-hypothesis-forces) counts forced changes but leaves their simultaneous retention open.

[Pooling three ordinary links](Pooled-Links.md#a-triple-with-a-two-color-deficit) forces 70 deficits against demand $2+e(A)$ even after keeping all repeated names and any intersecting subfamily per single name and anchor. [Arbitrary anchor sets](Pooled-Links.md#general-theorem) also allow unequal weights and fresh families. The open step is to control monochromatic extensions and conflict losses simultaneously.

[Twenty colors cannot carry the lower layers at 27](Common-Realization.md#twenty-colors-cannot-carry-the-lower-layers-at-27) with six units. In every trimming, at least 21 of 24 names serve sites with at most two marks. Thus degree-three decoding recovers every name. [Replay](remainder27.py) checks the price and shadow calculations. The empty remainder still requires excluding the decoded record itself. [Two disjoint large deletion palettes](Common-Realization.md#two-disjoint-large-deletion-palettes) also bound the residual price by five at 25 and 26 with six units.

[Arithmetic of common realization](Common-Realization.md#exact-decoding) reconstructs trimmed supports from joint counts through four sites. At degree three, with at least eight ordinary points, six units leave an intersecting remainder and six marks with a double leave a bipartite one. [Seven units](Common-Realization.md#the-remaining-graph-and-a-price-for-odd-cycles) forbid odd cycles shorter than nine and force exact saturation at nine. [Replay](common_realization.py) covers local reconstruction and price tests. The unresolved step is to force expensive remainders for all lower-layer realizations.

[Order 28 cannot be the first failure](ORDER28.md#theorem). That step left orders 16–27. [Shared crossing costs](ORDER28.md#a-local-inequality-with-a-global-cost) bound the sum of local excesses by the classes that can supply them. [Saturation](ORDER28.md#saturation-with-the-actual-number-of-single-hits) and [ordinary star packing](ORDER28.md#ordinary-star-packing) give 936 positive integer certificates. Run `leancap-run python3 -B check28.py`, `test28.py` and `audit28.py`. This is a first-failure reduction, so smaller orders still matter.

[Joint rainbow palettes](Rainbow-Joint.md#proof) test both sides with the same names. [Five unit marks](Rainbow-Joint.md#order-24-with-five-units) are excluded at 24–26 and [all five-mark patterns](Rainbow-Joint.md#all-five-mark-first-failures-at-26) at 26 in the minimum-mass reduction. At 27 with six units, exclude [three marked and one ordinary leaf](Rainbow-Joint.md#erased-centers-on-21-ordinary-points) and [four ordinary leaves](Rainbow-Joint.md#four-ordinary-leaves-at-27) at a marked center. The four-exception bound at a split also transfers. Replay with python-sat 1.9.dev27 using `rainbow_joint25.py`, `rainbow_joint24.py`, `rainbow_double26.py`, `rainbow_damage.py`. The 239 finite contradictions use separate propagation checks. The remaining challenge is to force an erasure or a joint palette contradiction without any four-leaf class.

[Ten unit marks](Ten-Units.md) force at most $n-8$ Hilton–Milner classes throughout orders 16–27. [Six exact prices](ten27.txt) exclude ten marks at order 27. [Palette and deletion compatibility](Coexistence.md) excludes four further patterns at 27, including [the last double](Coexistence.md#exclusion-with-a-marked-hm-center). This leaves **six, seven or eight unit marks** for the [common degree argument at 27](Upper-Layers.md#result-and-hypotheses). [Common palettes and repeated centers](Unit-Blocks.md#uniform-bounds-in-all-twelve-orders) give $u-k\le n-14$ for seven and eight units throughout orders 16–27. [Four columns on nine points](Fourteen-Columns.md) also give the six-unit bound $u-k\le n-14$ in the preferred saving. [The marked HM branch at six units](Fourteen-Columns.md#the-marked-hm-branch-at-six-units-is-impossible-at-27) is excluded at 27. The preferred HM ceilings at 27 for six, seven and eight units are respectively **13, 15 and 16**. [Actual facet overlap](Facet-Overlap.md) forces four common names at repeated pure sites with six units at orders 24–27. At 26–27 [even a single pure name](Facet-Overlap.md#even-one-pure-exception-forces-overlap-at-26-and-27) forces four shared names on each neighboring facet. At 27 at most one pure site repeats. [The crossing inequality on arbitrary layers](Shared-Crossings.md) also gives a separate joint deletion test on the actual incidences.

[Large classes at marked centers](marked-supply.md#theorem) force $2k+h+f\ge8$ at mass nine and $\ge13$ at ten, where $k$ counts marked Hilton–Milner centers, $h$ counts those repeated and $f$ counts other marked centers of large classes with four common leaves. One double and seven units require at least one such Hilton–Milner center. Ten units require two or more, with both repeated if exactly two. [Carrying the charge bound to the final deletion](marked-supply.md#spending-the-same-bound-at-the-final-deletion) leaves [one projection at thirteen](marked-supply.md#the-single-projection). Run `leancap-run python3 -B marked_supply.py`.

[At most one double](one-double.md#theorem) leaves **five through ten units or one double and four through seven units** in a minimum-mass first failure.  [A star and three further losses](top-star.md#theorem) preserve the three-mark price at arbitrary weights from order twenty. [Ignoring one deletion](top-star.md#ignoring-one-deletion) bounds the ordinary palette even at a point with every incident top pair damaged. Run `leancap-run python3 -B one_double.py`.

[At most two doubles](three-doubles.md#theorem) occur in a minimum-mass first failure. Two force the unique pattern $2,2,1,1,1,1$. In particular no double pays for a Hilton–Milner class or a list with four common points. The [six-mark argument](three-doubles.md#a-unit-hiltonmilner-center-restricts-all-three-doubles) uses the single name that can be absent at a double in a common six-point palette. Run `leancap-run python3 -B three_doubles.py`.

[Three retained marks](three-traces.md#theorem) allow all columns at three lower traces to be omitted, or a whole star of top losses with one lower trace. This holds for arbitrary weights at $n\ge17$. On six positive marks [three units with four common points in their lists](arbitrary-six.md#theorem) give a saving with a unit Hilton–Milner center at the same weights. For three doubles and three units [fully paying all doubles](multiple-repair.md#three-fully-paid-doubles) with such classes is impossible. The [multiple repair rule](multiple-repair.md#a-counting-rule) transfers several missing memberships on a common trace in arbitrary rank.

[Five marked points admit at most one double](heavier-five.md#theorem) in a minimum-mass first failure. At a double [two lists with four common points](double-lists.md#result) cannot both be short, and with at most three doubles cannot coexist at all. The [four-mark price with omissions in opposite columns](opposite-column.md#theorem) permits disjoint ordinary four-sets with only one shared name and a further complementary omission. Run `leancap-run python3 -B heavier_five.py`.

[Two doubles and three units](two-doubles-five.md#result) are impossible in a first failure. The price for [three marked points with any three missing incidences](two-doubles-five.md#three-arbitrary-losses-at-three-marks) holds for arbitrary weights at $n\ge20$. [Using both units in succession](two-doubles-five.md#repairing-a-double-in-two-steps) removes two classes with two exceptions at a double alongside one at a unit. Run `leancap-run python3 -B two_doubles_five.py`.

[Mass ten requires ten distinct unit marks](double-ten.md#result). With a double, [allowing other lists in a simultaneous transfer](mixed-extensions.md#allowing-further-classes-in-the-transfer) handles shared units. [A restriction within three of triangle size on eighteen points](surplus-degrees.md#a-restriction-lemma) admits two four-sets covering the original exceptions at a point or one of two completions. In the latter cases [degrees at ordinary points](surplus-degrees.md#the-degree-equation) rule out the last two profiles. Run `leancap-run python3 -B double_ten.py` and `leancap-run python3 -B surplus_degrees.py`.

[At most ten units of weight](mass-ten.md#theorem) remain in a first failure at rank five. [Deleting repeated centers in order](mass-ten.md#how-many-classes-lose-a-point) charges the other classes in their blocks. [The resulting table](mass-ten.md#replay-and-final-cases) has only eleven unit marks above this cutoff. Run `leancap-run python3 -B mass_ten.py`.

[A shared unit](across-blocks.md#the-shared-point) of two six-point blocks meeting in three or four points forces the four-set common to its exceptional sites outside both blocks. [Paying for earlier losses](across-blocks.md#paying-the-losses-of-earlier-erasures) lets up to three further units use simultaneous transfers. At three marks one can [omit every extension of two four-sets](across-blocks.md#two-variations-on-the-three-mark-price) each consisting of one mark and three ordinary points. [Seven centers on eleven unit marks](seven-blocks.md#the-configurations) use the four-mark comparisons or [a further transfer](seven-blocks.md#a-four-set-at-a-further-unit) according to which centers lie in each block.

[Erasing centers until three marks remain](sink-blocks.md#result) bounds unit Hilton–Milner centers by $z-4$ among $6\le z\le14$ marks for $n\ge16$. [Only blocks without an outside center](sink-blocks.md#which-blocks-leave-a-loss) still cost anything. [Disjoint groups](sink-blocks.md#a-price-with-losses-inside-disjoint-groups) of three to six ordinary points totaling at most eleven allow one loss per deletion of an ordinary point from the corresponding six-set completed by any of the three marks. [Palette growth inside six points](sparse-growth.md#omitting-everything-inside-six-points) permits all six ordinary omissions at once.

[Paying the entire weight at a center](paid-block.md#theorem) in Hilton–Milner classes is possible at most once on six positive points, at all orders from fourteen. [Dropping several names](paid-block.md#dropping-several-names) shows that two columns of demand $t+1$ on $N\ge8$ points, with $N-4+t$ names and at most $N-4$ left after each ordinary deletion, leave at least $t$ names unused on the pure five-sets.

[No triple mark](no-triple.md#theorem) and [the order-29 calculation](twentynine.md#result) left the previous joint test **$\chi_{11}(KG(n,5))=3n-8$ for $16\le n\le28$**. [Assigning the two- and three-exception classes](no-triple.md#four-more-assignments-suffice) uses at most four more weight units and permits deletion down to 10, 11 or 12 points. Run `leancap-run python3 -B no_triple.py`.

[Two lists of losses at three marks](two-short-lists.md#theorem) can each have three sites through a triple, two of them sharing a four-set. The theorem allows arbitrary weights and specifies the extra top-site losses and ordinary omissions. [One symbol for a whole group](two-short-lists.md#ordinary-lists-and-signs) works because the trace differences limit the sizes of the sides carrying both signs. [Palette growth with excess after deletions](sparse-growth.md#theorem) gives $N-5$ names from $N-6$ per deletion even with four units of total excess, for $N\ge16$ with up to three sites omitted.

[Three omitted ordinary sites with three marks](ordinary-holes.md#a-separate-symbol-for-a-missing-site) leave the price unchanged from 14 ordinary points onwards. In every rank a single extra symbol per missing site gives a cone on every affected signed face, provided each set one larger has a retained deletion. [At most one unit can have two exceptions](two-exception-units.md#result) with five marks. Both exceptions must be ordinary. With a sixth mark centering a unit Hilton–Milner class the same bound holds among the other units after excluding exception pairs sharing four points.

[A unit Hilton–Milner center at six marks](six-traces.md#result) can be obtained at the same weights $3,1^5$. The proof allows [the erased centers inside one another's traces](internal-units.md#separating-choices-at-disjoint-traces) and [a single ordinary point shared by all the exceptional sites](equal-traces.md#deleting-the-special-point).

[Four ordinary leaves at a unit mark](unit-columns.md#result) occur at most at $z-4$ units among $z$ marks. The proof [compensates arbitrary shortfalls in single-mark columns](unit-columns.md#compensation-with-intact-two-mark-sites) when all two-mark sites are intact. Among six marks of weights $1^6$, $2,1^5$ or $3,1^5$ in a minimum-mass saving on at least 17 points, even four leaves with just one ordinary point occur at most at two units.

[Repeated hits on triples](pair-overlap.md#result) and [a discount for several edges of one color](pair-overlap.md#pricing-the-two-bounds) sharpen the two-mark count. Run `leancap-run python3 -B check_pair_overlap.py`. [Counting every marked Hilton–Milner class](marked-copies.md#result) gives at most six at support eight and seven at support nine when at most one extra weight unit is present. With all weights one, [the same copies force repeated marked pairs](marked-copies.md#repetition-on-pairs-of-units).

[Colored edges on four-sets](colored-edges.md#result) bound the shortfall below two payments with a price on high degrees, edge colors and available edges. Each color may be a star of at most five edges or a triangle. [At one unit mark](colored-edges.md#a-single-marked-point) remove the edges of classes already counted at that mark. Run `leancap-run python3 -B check_colored_edges.py`.

[Order 29 cannot be a first failure](twentynine.md#result). Use the [exception bounds on both grounds](twentynine.md#exception-prices-on-two-grounds) and [three simultaneous deletion tests](twentynine.md#three-simultaneous-deletion-tests). [A single cycle](twentynine.md#eight-traces-on-a-cycle) can hide four triple traces and four quadruple traces in any arrangement. Run `leancap-run python3 -B twentynine.py` for the 1,042 integer certificates on 15 profiles.

[Order 30 cannot be a first failure](thirty.md#result). The [one-mark price](thirty.md#the-single-marks) counts distinct edge colors and keeps the forced payments through a double. With six unit marks [one split exception](thirty.md#six-unit-marks) excludes mixed marked stars from forcing a pair inside that exception. [Pricing that subset](thirty.md#pairs-inside-a-subset) covers the remaining case. Run `leancap-run python3 -B thirty.py` for the 698 integer certificates.

[Order 31 cannot be a first failure](thirtyone.md#result). [Charge the two-mark sites](paired-marks.md#result) using ordinary triples and the degree sequence from the single-mark layers. [The two-path bound](ordinary-paths.md#two-paths) also counts classes that a single cyclic order hides. Run `leancap-run python3 -B thirtyone.py`.

[Three distinct four-sets among six marks](distinct-traces.md#result) are impossible at three different unit centers when the traces each contain an ordinary point and at most one weight exceeds one. [Minimizing their exception counts together](distinct-traces.md#preserving-three-classes-while-transferring-exceptions) forces every exception to be tight at a marked leaf. [A special order for one triple](distinct-traces.md#ordering-the-vectors) keeps the signs consistent even when that triple loses all three columns.

[A triple mark leaves mass seven or eight](seven-three.md#result). The only possible weights then are $3,1^4$ and $3,1^5$. At support seven even a single Hilton–Milner center of weight one permits at most two more such units with a common four-set of exceptions inside its block. [Keeping the surviving exceptions](repair.md#keeping-the-surviving-exceptions) forces a unique triple for the traces meeting the seventh point outside the block.

[Simultaneous repair in every rank](joint-repair.md#result) erases unit centers whose exceptions extend fixed traces avoiding all the centers and remaining marks. [Following directed paths from a chosen name](joint-repair.md#choosing-the-names) handles repeated traces. [Three marks with extra names opposite each shortfall](three-compensated.md#theorem) restore the price even if whole columns are missing on specified traces. The extra names compensate the shortfall in the comparison with the opposite site.

[Moving centers among seven marks](seven-centers.md#result) leaves at most two more units with a common four-set of exceptions once two units center Hilton–Milner classes. With a triple and six units there must consequently be **exactly one** unit Hilton–Milner center. [Repairing the seventh point](seven-centers.md#repair-at-the-seventh-point) uses [two columns with a single exceptional trace](two-hm.md#two-columns-with-a-name-lost-at-each-point). [Omitting traces in any rank](spare-column.md#omitting-some-traces) works if every blocked set of size $k$ has a retained deletion and the omitted traces and blocks all contain consecutive pairs in one order.

[A triple mark forces all other marks to be units](triple-units.md#result). [Two classes at a repeated center](triple-units.md#repeated-centers-and-companions) permit keeping an extra point at the same price. [At least 926 members on sixteen points](triple-units.md#a-family-with-at-least-926-members) force a triangle, at most three exceptions or a common triple at some center. Run `leancap-run python3 -B triple_units.py`.

[Shortening one column as well as omitting two pairs](nine-centers.md#shortening-column-two) allows all four-sets inside five ordinary points or all four-sets containing a prescribed triple to be dropped from column two. [Five unit Hilton–Milner centers at support nine are impossible](nine-centers.md#five-centers). In the split case [two columns restore the ordinary deletion bounds](nine-centers.md#a-pair-and-a-triple) before using the other three centers.

[Four marks with two complementary pairs omitted](missing-pair.md#theorem) retain the full price even when all sites with marked part exactly $12$ or $34$ are removed. [Four entries per tuple](missing-pair.md#four-entries-distinguish-the-two-triples) suffice for the signs. This leaves [at most three unit Hilton–Milner centers at support eight](missing-pair.md#eight-positive-points).

[Two triangles of omissions](triangle-omissions.md#theorem) with one extra name in column four leave [at most two unit Hilton–Milner centers at support seven](triangle-omissions.md#seven-positive-points). The extra name comes from sites disjoint from the exception of their own center.

[A mark of weight three leaves just seven weight patterns](triple-mass.md#result), of mass seven through nine. [Three exceptions cost one extra unit of charge, four or more cost two](triple-mass.md#two-further-charges-under-restriction) for large classes without four common points in their exceptions. On any restriction, a small class whose size exceeds the bound for three exceptions gives a two-exception class on the original ground. Run `leancap-run python3 -B triple_mass.py`.

[Four Hilton–Milner centers on eight marked points](two-blocks.md#theorem) must share a single six-point block. [Two distinguished pairs](two-blocks.md#losing-one-name-at-every-ordinary-point) allow no coloring on exactly $m-1$ names in which deletion of each of the $m$ ordinary points loses a name. The first pair gives two columns. Using exactly one endpoint of the second pair raises the demand by one.

[Every mark has weight at most three](paid-centers.md#result) in a minimum-mass first failure. This gives the fold 16 test at price $4n-8$ before the [improvement at sixteen](triple-units.md#result). [Charge each long list at an intermediate order](paid-centers.md#counting-long-lists-before-deleting-them) to limit the losses when removing its class later. [Classes assigned to marks](paid-centers.md#removing-the-unassigned-classes) can stay until their centers go. Run `leancap-run python3 -B paid_centers.py`.

[No mark of weight five](sorted-link.md#result) gives an earlier reduction to fold 21. The [original link and the points of least surplus](sorted-link.md#pricing-the-original-link-after-sorting) give a joint count at any weight. Keeping the marks in the sum adds their mass off the center to the size of the smaller ground. Run `leancap-run python3 -B sorted_link.py`.

[All folds at fifteen](unpaid-fifteen.md#theorem) give the exact price **$7+W$** for ordinary demand plus arbitrary marks. A first failure at rank five must have **16 to 27 points**. [Assign an unpaid mark or delete two classes there](unpaid-fifteen.md#refining-the-choices-on-fifteen). Two classes at one unit mark with common exception triples have disjoint or identical triples in support five. When a triple misses a site, [the shorter list](short-tails.md#theorem) lets the matching avoid a third or fourth prescription. [Replay the last two cases](unpaid-fifteen.md#replay) with `leancap-run python3 -B unpaid_fifteen.py`.

[Short lists without a common triple](short-tails.md#theorem) give at most five exceptions or a four-set in all but two of them for nontriangles of charge at most 329 on fifteen points or 198 on fourteen. [The shorter rows](short-tails.md#theorem) also allow just one outlier or none. Run `leancap-run python3 -B short_tails.py`.

[Eight or nine small classes at fifteen](two-unpaid.md#result) leave three or four marks unpaid. [Hitting two short traces in a cycle](two-unpaid.md#a-cycle-hitting-two-short-traces) allows fifteen arbitrary five-sets beside two triples on fourteen points. When the triples meet in one point, use that point in one of the prescribed edges. Run `leancap-run python3 -B two_unpaid.py`.

[At least seven small classes at fifteen](six-units.md#result) leave at least two unassigned marks. [The deletion test for full choices](six-units.md#the-deletion-test-for-full-choices) keeps the individual prices of the full marks. Two classes offering only full points cannot both have a free choice. [The two cheapest classes on fourteen](six-units.md#two-cheapest-on-the-restriction) resolve the last comparison. Run `leancap-run python3 -B six_units.py`.

[Exactly one surplus point is necessary at fifteen](filled-units.md#result). The [three cheapest deletions](filled-units.md#three-classes-with-only-full-choices) bound the classes unavailable for the missing assignments. [Five of six prescriptions](filled-units.md#a-matching-for-five-of-six-prescriptions) suffice after one deletion, and [Hall's condition](filled-units.md#halls-condition-at-nine-and-ten) follows also for the two largest groups of small classes. Run `leancap-run python3 -B filled_units.py`.

[Moving a Hilton–Milner center](moving-hm.md#theorem) in a six-point support at any order $n\ge14$ leaves at most one other unit mark with a class whose exceptions contain a common four-set. [Transferring the other exceptions](moving-hm.md#transferring-the-other-exceptions) replaces a class by a full Hilton–Milner class with the same weights, using the new members to pay every drop.

[Two columns on $N\ge8$ ordinary points](two-hm.md#two-columns-with-a-name-lost-at-each-point) with two names per entry, $N-3$ names overall and one name lost by deleting any ordinary point cannot use every name on pure sites. [Six marked points at any order from fourteen](two-hm.md#theorem) therefore allow at most one unit center of Hilton–Milner classes.

[One extra color from two columns](spare-column.md#theorem) works in every rank $k$. On $s\ge2k-2$ points with two added points, require two names at sets using just one of them, one at ordinary sets and none at sets using both. The price is at least $s-2k+5$ even after forbidding disjoint ordinary blocks of size at least two, any two totaling at least $k+2$. [Comparing two maps](spare-column.md#comparing-with-a-fixed-choice-of-columns) lets the asymmetric one avoid any prescribed name.

[On $k$ pairs plus a marked pair](paired-columns.md#theorem) the exact price is $A+B+2$ in every rank $k\ge2$ for column demands $A,B\ge1$ and ordinary demand one, even retaining only partial transversals. [A map from a cube into a graph of girth at least five](paired-columns.md#antipodes-in-a-tree) taking edges to edges or points sends some antipodes to equal or adjacent vertices.

[Three marks with one pair of columns removed](thin-three.md#theorem) allow the entire $12$ column, any intersecting part of the $3$ column and one loss at each top site over a fixed ordinary triple to be omitted together. [A six-point block](thin-three.md#six-point-blocks-of-unit-centers) therefore permits at most $z-4$ distinct Hilton–Milner centers of weight one when $z=6,7,8$ points have positive weight.

[A linear forest with five edges](five-edges.md#theorem) extends to hit five more prescribed five-sets. A pair and five triples also admit a linear forest. [On any fourteen points out of fifteen](five-edges.md#one-unpaid-mark-at-fifteen), the large exception lists leave room for a pair or a triple with an outlier at total charge at most 1353. Run `leancap-run bash replay-five-edges.sh`.

[One forbidden triangle vertex](seven-units.md#one-forbidden-triangle-vertex) still allows three traces to be hit unless both fixed triples use it. [Deleting that vertex and an extra class](seven-units.md#four-triangles-at-one-unpaid-point) resolves this obstruction. An independent calculation for seven and eight small classes with no surplus uses `leancap-run python3 -B seven_units.py`.

[Only unit marks at fifteen](unit-fifteen.md#result) lower the sufficient test to **fold 6 at price 22**. If every class has a choice of centers, [one class with all choices full and another with one](unit-fifteen.md#one-class-with-all-choices-full-and-another-with-one) suffice to remove two. Run `leancap-run python3 -B unit_fifteen.py`. The [final unit calculation](unpaid-fifteen.md#theorem) proves the equality.

[A double mark at fifteen leaves at least two units unpaid](six-double.md#result), with seven or eight small classes. [Two triangles and two designated four-sets](six-double.md#two-triangles-and-two-designated-four-sets) can be removed together by choosing centers before completing a matching. The [capacity bound](six-double.md#enumerating-the-choices) applies at each offered center. Run `leancap-run python3 -B six_double.py`.

[A double mark at fifteen requires exactly one surplus point](filled-double.md#result). To eliminate no surplus, [count how many classes can use each center](filled-double.md#how-many-can-use-a-deficit-point) and [price the three cheapest classes with full choices](filled-double.md#pricing-three-classes-with-full-choices). [Six triangles](filled-double.md#six-triangles-meeting-two-deficit-points) leave disjoint prescriptions after two unpaid points are removed. Run `leancap-run python3 -B filled_double.py`.

[At most one surplus point at fifteen](last-triples.md#result) leaves at least six classes of size at most 726, and at least seven without a surplus. The [three comparisons](last-triples.md#three-remaining-comparisons) surviving the four-leaf exclusion fail by [two prescribed triples](last-triples.md#two-matching-bounds) and a count off the unpaid marks. Run `leancap-run bash replay-last-triples.sh`.

[Four lists at two unit marks](four-cores-fifteen.md#theorem) in a five-mark failure at fifteen cannot each have a common four-set. [Palette equalities across the two centers](four-cores-fifteen.md#which-four-sets-may-meet) allow disjoint edges on ordinary points alone, so the [five-pair result](paired-thirteen.md#theorem) applies.

[At size 369 on thirteen points](size-369.md#theorem) at most thirteen exceptions, a pair with one outlier or two four-sets suffice. [The two largest exception degrees](size-369.md#testing-both-largest-degrees) give exact codegree sums for the remaining points, with a common pair forced from 38 exceptions up. Run `leancap-run python3 -B size_369.py`.

[An unpaid mark is necessary at fifteen](paid-fifteen.md#result). The large classes leave at least one mark unit uncovered in their center assignments. [Five groups of three sites](paid-fifteen.md#five-groups-of-three-sites) settle the last comparison without a surplus. Run `leancap-run python3 -B paid_fifteen.py` and the seven-pair replay at budget six.

[Five colors on fourteen points miss at least 24 sites](paired-fourteen.md#theorem). [Completing seven pairs](paired-fourteen.md#completing-a-perfect-matching) makes all prescribed five-sets and four-sets unstable at total cost at most seven after pairing. [Inserting a point](paired-fourteen.md#inserting-a-fifteenth-point) gives fourteen sites on fifteen points. Run `leancap-run bash replay-cycle-cover.sh 7`, or use `6` for the shorter bound.

[No four transversal pairs at a unit mark](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark) in any five-mark saving. Two colors whose exceptions share respective triples at such a mark must use equal or disjoint triples. [Two omitted sites at an ordinary pair](two-omissions.md#theorem) and [three at an ordinary triple](three-omissions.md#theorem) preserve the four-mark price. [Completing the tuple on each edge](three-omissions.md#completing-a-tuple-on-an-edge) allows the missing entries to depend on the opposite triple.

[No four ordinary leaves at a fifth unit mark](virtual-foursets.md#no-four-ordinary-leaves-at-a-fifth-mark) rules out any color with all exceptions extending one ordinary four-set. [Two losses](two-columns.md#theorem) preserve the four-mark price if the damaged sites and an ordinary extension share a name. [One intact column](one-column.md#theorem) allows three losses by changing the sign at a tie. [Ordinary four-sets](virtual-foursets.md#theorem) allow shortening every marked extension of a family of four-sets under a deletion bound. [An exceptional singleton](virtual-foursets.md#correcting-the-boundary-at-one-point) contributes zero in aggregate.

[Two surplus points force exactly five unit marks at fifteen](unit-surpluses.md#result). Three distributions remain, with five through seven small classes. [All restrictions of size at least 375](unit-surpluses.md#all-large-restrictions-must-use-the-unpaid-point) in the excluded cases would have needed the same center. Run `leancap-run python3 -B unit_surpluses.py`.

[At size 375 on thirteen](size-375.md#theorem) the exceptions at a maximum-degree point number at most 120. They admit a pair with two outliers or a cover by two four-sets unless there are at most thirteen. [Keeping the exact sum of degrees](size-375.md#using-the-maximum-degree-twice) sharpens the variance bound. Two four-sets are needed already at size 376. Run `leancap-run python3 -B size_375.py`.

[Two surplus points must both be unit marks](strict-lists.md#theorem). At a uniquely heaviest mark [common triples of exceptions](strict-lists.md#disjoint-or-identical-triples) at different classes must coincide or be disjoint. [A matching through a pair](strict-lists.md#a-pair-beside-five-four-sets) uses that restriction, and [four triples on ten points](strict-lists.md#four-triples-and-complementary-pairs) encounter at most 78 complementary pairs. Six distributions remain with two surpluses. Run `leancap-run bash replay-strict-lists.sh` and `leancap-run python3 -B strict_surplus.py`.

[Two surplus points at fifteen](two-surpluses.md#result) must both be marked. All large classes have marked centers and at least two exceptions. Eight of 700 distributions remain, each with five or six marks. [Testing every potential center of a triangle](two-surpluses.md#when-centers-coincide) uses the matching obstruction with the remaining marks, and [counts on nine through twelve points](two-surpluses.md#counting-on-further-restrictions) use the same centers. Run `leancap-run python3 -B two_surpluses.py`.

[One or two prescribed traces beside four-sets](mixed-lists.md#theorem) admit a matching retaining at most nine entries. Two triples allow 23 arbitrary sites or four four-sets and three arbitrary sites, counting repeated losses. [Combining matching pools](mixed-lists.md#choosing-a-pool) can help even when no matching hits all the four-sets. Run `leancap-run bash replay-mixed-lists.sh`.

[At least five small classes at fifteen](four-small.md#theorem) have size at most 726. [Counting outside several centers](four-small.md#counting-outside-several-centers) combines the eleven-point loss bound with complementary pairs on ten. [At size 661](four-small.md#charge-340), a five-family on fifteen points lies in a triangle up to three sites or has at most 24 exceptions on every ten points avoiding one center. Run `leancap-run python3 -B four_small.py`.

[A triple beside five exception lists](triple-lists.md#theorem) can be hit on twelve points while retaining at most nine entries, including two arbitrary extra sites. Each list may have up to four entries or extend one four-set up to one outlier. [Allowing one missed four-set](triple-lists.md#frequency-test) handles the 86 configurations in which all five cannot be hit. Run `leancap-run bash replay-triple-lists.sh`.

[Four colors on thirteen points miss at least 27 sites](cycle-cover.md#theorem). A cyclic order can make every one of $a$ five-sets and $q$ four-sets unstable when $a+3q\le26$, or even 27 for $q>0$. [Covering the completions of six pairs](cycle-cover.md#covering-all-completions) gives a finite proof by maximizing the number of new cycles covered per unit cost. Run `leancap-run bash replay-cycle-cover.sh 12`. The default gives 24 and 25 in place of 26 and 27.

[No two double marks at fifteen](doubles-fifteen.md#result) leaves four through nine units with a single double, or five through twelve units alone. [Nine arbitrary four-sets](doubles-fifteen.md#nine-four-sets-in-a-cycle) can all be made unstable on one cycle. [Removing a medium class](doubles-fifteen.md#removing-a-medium-class) uses different allowances according to whether any mark is still unpaid. Run `leancap-run python3 -B doubles_fifteen.py`.

[At most two surplus points at fifteen](low-fifteen.md#result) hold just one extra large class each. At most three points are doubly marked. [Four simultaneous deletions](low-fifteen.md#four-deletions-and-seven-lists) use a bound of 84 on losses at eleven. Three deletions can leave seven lists on twelve points. Run `leancap-run python3 -B low_fifteen.py`.

[At least 85 missing incidences](losses-eleven.md#theorem) are necessary to save a color on eleven points with arbitrary weights. [Forcing three high degrees](losses-eleven.md#a-class-close-to-a-triangle) gives at most nine outliers from a triangle for an intersecting family of size at least 189 and diversity at least 42. Run `python3 -B losses_eleven.py`.

[Ten losses on every matching](ten-losses.md#theorem) is sharp with **arbitrary point weights** on twelve points. Saving one color costs at least **42 missing incidences** on all five-sets, [27 away from a pair or 34 away from a triple](ten-losses.md#ignoring-a-pair-or-triple). [Matching the nonlinear part](ten-losses.md#matching-the-nonlinear-part) bounds the number of non-coordinate signs independently of the weights. [Allocating the remaining weights](ten-losses.md#paying-the-directions) is a six-variable discrete convex minimization. Run `leancap-run bash replay-ten-losses.sh`.

[Covering missed edges by squares](square-cover.md#theorem) gives **$h+4q\ge42$** if all five-sets missed by three intersecting families on twelve points lie among $h$ sites or contain one of $q$ specified four-sets. On a single matching the sharp bound is $h+2q\ge10$. [Splitting a square between its even vertices](square-cover.md#charging-each-end-separately) gives the bound for partial palettes before the two choices are coupled. Run `leancap-run bash replay-square-cover.sh`.

[Restriction above triangle size](projection.md#theorem) of a maximal intersecting five-family no larger than a triangle preserves **all exceptions** at a new maximum-degree point when $13\le m<n\le36$. At most three survive. [A deleted point](projection.md#an-exception-using-a-deleted-point) would force a common quadruple up to one outlier, which already makes the original family large. At twelve there is one extra case. Run `python3 -B projection.py`.

[Pair transversals on a smaller ground](retained-five.md#theorem) give the five-family capacity indexed by the **original** pairs retained, for every restriction to at least twelve points. A new pair in any nonstar completion saves at least eleven memberships. [The disjoint lists of missing extensions](retained-five.md#a-restriction-bound-in-every-rank) work at any rank. Run `python3 -B retained_five.py`.

[A pair of unit marks](paired-marks.md#result) leaves a demand between zero and three on ordinary triples. [Count the triples](paired-marks.md#counting-the-shortfall) by the number of vertices hit by crossing groups and by the ordinary edges incident to the others. [The two single-mark layers](paired-marks.md#linking-the-two-marks-to-their-individual-layers) bound the extremes of the hit count. Run `leancap-run python3 -B check_paired_marks.py`.

[Two paths on one cycle](ordinary-paths.md#two-paths) hide two ordinary Hilton–Milner classes with three marked leaves when at least five occur on six marks. [Four ordinary leaves at a mark](ordinary-paths.md#four-leaves-at-a-mark) give either no ordinary site or at most $n-5$ unforced members. [Counting classes with their multiplicities](ordinary-paths.md#counting-classes-at-marked-centers) and [separating the triangle prices](ordinary-paths.md#triangles-by-number-of-marked-leaves) restrict the other colors.

[Order 32 cannot be a first failure](thirtytwo.md#result). On ordinary five-sets, [hide every class containing a prescribed trace](thirtytwo.md#hiding-classes-on-a-cycle) when the traces admit a common cycle. Each class can also [delete points, pay for pairs or count its remaining members](thirtytwo.md#pricing-deletion-of-ordinary-points). This lower bound applies to any cover of all five-sets. Run `leancap-run python3 -B thirtytwo.py`.

[Order 33 cannot be a first failure](thirtythree.md#result). On [independent four-sets with at most one crossing edge](thirtythree.md#zero-or-one-crossing-edge) a unit mark needs payments outside every forced pair. [Price high degrees](thirtythree.md#an-edge-price-paid-out-of-high-degrees) to bound this shortfall together with the ordinary independent five-sets. Run `leancap-run python3 -B thirtythree.py` and `leancap-run python3 -B check_nonforced.py`.

[Order 34 cannot be a first failure](thirtyfour.md#result). A simple graph with few triangles has many independent five-sets, counted by [recursion on nonneighbors](thirtyfour.md#a-recursion-on-nonneighbors). Use [the repeated color and the closing edge](thirtyfour.md#which-colors-can-close-a-triangle) to bound triangles in two ways. Run `leancap-run python3 -B thirtyfour.py` for the 38 price rows and `leancap-run python3 -B check_triangle_prices.py` for the direct graph checks.

[Order 35 cannot be a first failure](thirtyfive.md#result). In any first failure at order at least fifteen, [at most four distinct ordinary Hilton–Milner exceptions can pairwise intersect](thirtyfive.md#four-distinct-intersecting-exceptions). [A repeated exception at different centers](thirtyfive.md#four-leaf-classes-with-six-marks) forces other classes to serve two prescribed sites. At the same center [two identical singletons](thirtyfive.md#identical-singleton-groups) force additional waste. Run `leancap-run python3 -B thirtyfive.py`.

[Order 36 cannot be a first failure](thirtysix.md#result). On an ordinary graph [count independent sets and charge low degrees together](thirtysix.md#the-two-layers). If many edges touch neighbors of a unit mark, [each endpoint forces additional waste](thirtysix.md#disjoint-groups-and-individual-endpoints) on saturated four-sets. The [32 price rows](thirtysix.txt) cover eleven profiles. Run `leancap-run python3 -B thirtysix.py`.

[The double-demand theorem](five.md#theorems) proves the residue-three formula at every order by [batch deletion](five.md#batch-deletion). The [general cycle lemma](five.md#a-general-cycle-lemma) reserves earlier steps of a linear forest to protect later cuts. The [single-demand certificates](five.md#single-demand-certificates), [two stages of cloning](forty.md#result), [repeated traces](thirtyseven.md#result), [saturated four-sets](thirtysix.md#result), [intersecting exceptions](thirtyfive.md#result), [triangle prices](thirtyfour.md#result), [extra payments on four-sets](thirtythree.md#result) and [three bounds on ordinary members](thirtytwo.md#result) reduce the upper end of the other frontier to 31. Run `leancap-run python3 -B five.py` and compare [five.txt](five.txt). The [713 price rows](prices.txt) are inputs checked by exact arithmetic. The principal open question is to eliminate the remaining marked residuals, starting with order 16 for single demand.

[All folds at fourteen](fourteen.md#theorem) give price **$6+W$** at base one with arbitrary weights. [A third point after fixing a pair](fourteen.md#two-more-trace-bounds) controls lists of up to eighteen exceptions. [Assigning the remaining marks](fourteen.md#assignments-and-deletions) would leave just five colors on a stable copy. When three triangles might obstruct this step, [count off the unassigned marks](fourteen.md#three-unassigned-marks). Run `python3 -B fourteen.py`.

[No triple mark at fifteen](triple-fifteen.md#result) lowers the sufficient test to **fold 11 at price 37**. [Giving a class to the last shortfall](triple-fifteen.md#schedules-with-at-most-one-surplus-point) would make all exceptional sites unstable in one cycle. With [two surplus points](triple-fifteen.md#two-surplus-points) every class of size 672 through 726 would have to use a center with a shortfall. Run `leancap-run python3 -B triple_fifteen.py` and the ten-loss replay.

[At most three on a mark at fifteen](fifteen-weights.md#result) gives the sufficient test **fold 16 at price 52**. [Any three low-weight centers](fifteen-weights.md#three-centers) can absorb at most two surplus classes. [Returning to the restricted sizes](fifteen-weights.md#charges-after-deletion) forces concentration at the heaviest mark. Run `python3 -B fifteen_weights.py`.

[One triple and four through seven units](surplus-fifteen.md#result) are the only remaining weight profiles with maximum three. [Charging the lost members of Hilton–Milner exceptions](surplus-fifteen.md#charging-a-deleted-set) and [three simultaneous deletions](surplus-fifteen.md#three-deletions) leave 68 center distributions. Each surplus point has just one extra class and there are at most two such points. Run `leancap-run python3 -B surplus_fifteen.py`.

[At least five small classes](middle-fifteen.md#result) leave 27 distributions with a triple mark at fifteen. [Choosing the class on fourteen](middle-fifteen.md#the-two-deletions-at-fifteen) preserves information about its exceptions even when its center disappears at thirteen. [Choosing which triangle vertex to remove](middle-fifteen.md#three-ways-of-making-a-matching) keeps arbitrary sites with probability at most $16/63$ on the final matching. Run `leancap-run python3 -B middle_fifteen.py`.

[A common triple down to 672 members](wide-fifteen.md#theorem) covers all but at most two exceptions of any intersecting five-family on fifteen points unless the family lies in a triangle. [The gap in diversity](wide-fifteen.md#the-two-ranges) runs from 56 to 165. At size at least 697 one outlier suffices. Run `leancap-run python3 -B wide_fifteen.py`.

[An extra point on at least one side](rainbow-slots.md#result) is necessary at order 26. [Two cycle tests](rainbow-slots.md#two-cycle-tests) compare sites disjoint from an eleven-point ground. [Two fours and a triple can mix one side with the outside](rainbow-slots.md#mixing-one-side-with-the-outside-points) after removing a restricted outside site. [The last singleton case](rainbow-slots.md#a-singleton-group) replays with `leancap-run python3 -B rainbow_slots.py`.

[Every singleton run has size three at order 26](rainbow-triples.md#result) in the least five-mark failure. [Two steps preserve a palette difference](rainbow-triples.md#a-bipartite-graph-of-sites), forcing bipartiteness on the outside sites with one mark that use only the shared palette. On four remaining marks a [connected graph of splits](rainbow-triples.md#complementary-marked-pairs) excludes complementary disjoint triples. [Reordering the remaining nine vertices](rainbow-triples.md#reordering-after-deletion) gives a degree test for removing any such site. [Replay](rainbow-triples.md#replay-on-nine-vertices) with C++17.

[In a pure exception among six marks](split-traces.md#result) a unit has at most one distinct mixed four-set with at least two ordinary leaves. A split between two ordinary centers excludes all mixed four-sets there, even when the class misses the pure site. [Keeping just the surviving exceptions](split-traces.md#a-four-set-missing-the-exception) preserves both ordinary centers.

[Four ordinary leaves at a sixth unit mark](rainbow-columns.md#result) are impossible from order 28, for arbitrary weights on the other five marks. [Several short columns](rainbow-columns.md#the-five-mark-lemma-with-losses) can share a name on each affected four-set. When the repair changes ordinary memberships [choose between the original and repaired families](rainbow-columns.md#ordering-after-the-transfers) according to the index of the name.

[Keeping only the original ordinary indices](rainbow-erasure.md#ordering-only-original-ordinary-points) lets the five-mark argument survive erasures, even with holes on the sites with four retained marks. With 22 originally ordinary points, [no unit at support six](rainbow-erasure.md#a-class-at-the-sixth-mark) can have three marked leaves and one ordinary leaf. [A split exception](rainbow-erasure.md#a-split-exception) then requires four or more exceptions at any three-leaf marked center inside it whose leaves are all marks.

[Four groups outside a rainbow pair](rainbow-greedy.md#result) bound the first failure on five marks by **26**. Two disjoint ordinary fours and a triple [force a common palette](rainbow-greedy.md#two-fours-and-a-triple) when they accept disjoint sets of one, one and two marks. [After two greedy groups](rainbow-greedy.md#the-forest-after-two-choices) the remaining graph is a forest. [Replay the eleven-vertex check](rainbow-greedy.md#replay) with a C++17 compiler.

[Ordering exceptions outside a rainbow pair](rainbow-exceptions.md#theorem) bounds the first failure with five marked points by **27** for arbitrary weights. The [ordering lemma](rainbow-exceptions.md#a-general-ordering-argument) in rank $k$ gives at most $(k-1)^2$ outside points when the indexed colors cannot be deleted together. [Omit one mark and pair the other points](rainbow-exceptions.md#independent-points-and-the-equality-case) to exclude two more orders and restrict the equality case. [At most ten](rainbow-exceptions.md#ten-ordinary-hiltonmilner-exceptions) ordinary Hilton–Milner exceptions can contain an ordinary point.

[Five weighted points force a rainbow pair](five-squares.md#theorem) of disjoint ordinary four-sets using **the same three outside names**. Count only sites with at least two ordinary points on each side. The other $m-8$ outside names occur on both ordinary complements, one per remaining point. [All square boundaries fill](five-squares.md#only-the-sphere-on-three-names-remains) for arbitrary weights. The open task at five marks is to fill the two-spheres at such pairs or exclude their obstruction by the marked palettes.

[The total degree over rainbow pairs is odd](sphere-parity.md#why-the-links-have-odd-total-degree). [A cochain on the octahedron](sphere-parity.md#a-cochain-on-the-octahedron) computes it using only chains through size six. For each three-name list, orient the pairs arbitrarily and count the extensions of each ordered pair of triples. Where that count is symmetric, only interlacing triples contribute. [Asymmetry](sphere-parity.md#the-directed-coefficient) requires an extra ordinary name off each triple.

[The asymmetric correction](sphere-defects.md#formula-for-any-collection-in-the-parity-test) is an unordered sum on deficient triple pairs. A nonzero correction needs at least eight ordinary points. [A cycle in each side with even alternating count](sphere-defects.md#exactly-which-defects-occur-in-the-abstract-chain-problem) is exactly a double deletion of a disjoint-pair chain, in every rank, and can be filled on its own support. The filling may introduce pairs without the original palettes.

[Symmetric sphere parity on any number of points](sphere-stars.md#theorem) equals the parity of alternating four-set pairs in every order and of [linked tetrahedral boundaries in every general-position placement in five dimensions](sphere-stars.md#a-geometric-test-in-dimension-five). [Eliminating one point at a time](sphere-stars.md#removing-a-point) decomposes every even-incidence collection of disjoint equal-size sets into stars and one possible complete set of complementary splits, in every rank. Can the palettes give a placement avoiding all links, or control the asymmetric triple pairs?

[A symmetric odd contribution supported on nine ordinary points](sphere-nine.md#theorem) consists exactly of the monochromatic edges of a binary coloring of their four-sets. [The cut lemma in every rank](sphere-nine.md#a-cut-lemma-in-every-rank) integrates the six-edge parity equations on the Johnson graph. [Mixed traces of different indexed names](sphere-nine.md#mixed-traces-of-different-names) exclude six intersection patterns by odd cycles. Run `python3 -B sphere_nine.py`. The remaining question on nine points is whether the forbidden edges must contain an odd cycle.

[Four colors on the triples](sphere-colors.md#a-sufficient-condition-for-zero-parity) give zero in the symmetric case if the colors on opposite four-sets are disjoint and at most three are seen opposite any pair. The proof chooses orientations to force all four colors opposite the same pair. [A separating column](sphere-colors.md#a-source-of-distinct-colors) always exists at each pair of disjoint four-sets with only $W+4$ names. The marked-pair tuples on opposite sides must therefore differ.

[All five weights on mixed sites](mixed-thirteen.md#theorem) give the exact price $W+5$ on an eight-five split, **omitting all 57 pure sites**. [Two traces beside a list](mixed-thirteen.md#two-traces-and-one-further-list) can be hidden with at most nine losses even with eight points whose pure sites are missing. [Every rainbow pair needs a crossing ordinary trace](mixed-thirteen.md#consequence-for-the-three-name-obstruction) hitting one of its ordinary colors, and a symmetric obstruction must use more than eight points. Run `leancap-run python3 -B mixed_thirteen.py`.

[Five pairs and three free points](paired-thirteen.md#theorem) cost $W+5$ on thirteen points with arbitrary weights on the free points, using only sites taking at most one endpoint per pair. [A chain of swaps on a cube](paired-thirteen.md#a-square-with-three-names) works in every dimension. [Two marked columns](paired-thirteen.md#checking-the-rainbow-square) suffice to rule out the rainbow square on the five-cube. Run `leancap-run python3 -B paired_thirteen.py`. It remains open on this smaller family to allow weights on one or both endpoints of a pair.

[Ignoring all pure sites at thirteen with two weights](mixed-two.md#theorem) gives a different local alternative on eleven points. [Only 378 ordinary sites](mixed-two.md#a-restricted-local-alternative) force four names in eight points or three common names on two seven-sets covering the ground. [Taking the majority on each four-set](mixed-two.md#a-majority-on-ordinary-four-sets) reduces to five cases. Run `leancap-run python3 -B mixed_two.py`.

The [earlier alternative with five alternating points](five-palettes.md#coupling-to-the-ordinary-coloring) allows a four-set opposite a triple with two common outside names. [Two tuples on triples](five-palettes.md#only-two-tuples-in-the-presence-of-disjoint-triples) fix the signs when just one name is available. [Taking boundaries from both directions](five-palettes.md#a-boundary-from-each-direction) couples an argument on growing lists with the ordinary coloring on the remaining points.

[Three disjoint triples](five-blocks.md#theorem) in a family closed under subsets, with one of the triples disjoint from a four-set, force a partition into marked stars and three labels when only $W+3$ names are available. [Two fixed pairs](five-blocks.md#two-fixed-pairs) prevent a path of exchanges from reversing two triples. [Choosing the edge between signs](five-bridges.md#theorem) rules out this whole case in the two-name alternative. For each triple with a disjoint active four-set, all active triples avoiding it must be pairwise intersecting.

[No reversal for arbitrary weights](turn-palettes.md#theorem) makes the two-name alternative require [a triple missing a name inside the four-set](turn-palettes.md#consequence-for-the-two-name-alternative). [The general selection lemma](turn-palettes.md#the-general-selection-lemma) works for any graph of incompatible columns on triples, with one spare name per column off each pair. An exchange forces one joint choice of palettes, disjoint on adjacent columns, with identical extra names whenever both ends of a run deviate.

[An odd cycle of four-sets forces a triangle](fourset-graph.md#theorem) when adjacency means intersection of size at most one and only $W+3$ names occur on the active traces. In fact no simple odd cycle has length at least five. Thus all four-sets in the remaining two-name case split into two 2-intersecting families. [The three-color obstruction](fourset-graph.md#a-three-color-obstruction) needs only a proper coloring on triples in the cycle using at most two colors off each pair.

[The exact parity test](two-name-parity.md#what-the-test-decides) detects whether any prescribed collection of two-name boundaries can be filled simultaneously with the choices at size five fixed. [Two necessary missing names](two-name-parity.md#a-pair-and-a-triple-must-both-be-deficient) occur on a triple in a four-set and a pair in the opposite triple, possibly in different members of the same collection.

[A bipartite graph on tuples](tuple-graph.md#theorem) gives opposite preferences for triples sharing just one point when their two remaining pairs extend to disjoint triples avoiding that point with one extra name. This name may vary between edges. [Shortening three edges to one](tuple-graph.md#shortening-three-edges-to-one) works at two uniquely represented tuples. Five or more distinct tuples on a cycle force all its representatives onto five points.

[Descent to two pairs](pair-parity.md#result) gives a symmetric parity weight on disjoint pairs each missing a name. An obstruction requires odd total weight on interlacing pairs. [An odd degree](pair-parity.md#when-a-degree-can-be-odd) in one argument requires a triple with a name on only some of its pairs and none of its ten marked-pair entries. This choice of small chains does not retain the earlier five alternating points.

[Four-sets with disjoint partners](paired-foursets.md#theorem) admit a three-coloring of their triples with at most two colors off any active pair. In particular four disjoint pairs cannot give all four unions across a two-by-two split. [When both orientations contribute](paired-foursets.md#when-both-orientations-contribute), the two pairs of extra points must intersect in exactly one point.

[Exchanging two pairs](symmetric-pairs.md#theorem) eliminates every subcollection with symmetric directed coefficient in the interlacing test. The three possible extensions on each side give a six-cycle of triples. [The colors cannot exchange](symmetric-pairs.md#the-colors-cannot-exchange) since they would have to reverse two nonadjacent positions on a path. An obstruction requires an odd number of full-triple extensions over some disjoint pair of deficient pairs.

[Even crossing number from four-set witnesses](crossing-pairs.md#theorem) handles asymmetric coefficients too whenever the graph of neighbors of each pair has even degrees. Each interlacing pair needs two active four-sets meeting in at most one point, each containing its own pair and missing the other. [The two-point test](crossing-pairs.md#a-three-color-test-at-two-points) requires all six off-diagonal entries of a three-color matrix to be one.

[Opposite preferences with prescribed values](pair-preferences.md#theorem) prevent the [odd degree pattern](five-squares.md#checking-even-degrees). With an intersecting family of triples using one outside name, choose at the opposite **pair** and keep decision zero when all ten sites there use the name and an empty pair avoids it. [Opposite parts differ in every entry](tuple-graph.md#opposite-parts-differ-in-every-entry), bounding the possibilities along a path. Run `python3 -B pair_paths.py` for the [short path check](pair-preferences.md#short-path-check).

[One spare per marked pair](five-majority.md#theorem) on a connected nonbipartite graph forces nine of the ten entries to be constant. [Lifting a reversal to a tree](triple-lifts.md#theorem) uses only the list bound on triples avoiding each pair. [Winding on a pentagon](triple-winding.md#theorem) gives a shorter alternative with three names after removing fixed marked stars.

[Two complementary marked pairs](two-tracks.md#theorem) rule out reversal even with one mark of arbitrary weight and fixed star names only at the other four marks at changes of the moving side. [Moving two ordered pairs on a tree](two-tracks.md#a-fact-about-moving-two-ordered-pairs) forces either constant positions or a branch used by both coordinates under the two cross inequalities.

[Four marked points at every order](four-marks.md#theorem) cost **$n-8+W$** at base one. A first uniform failure requires **at least five distinct residual marks**. The [joint tests](five.md#theorems) use fold 21 at orders sixteen through thirty-three. [A triangle and a further pair](four-marks.md#a-triangle-and-a-further-pair) obstruct single-mark sites that avoid a common list, by prescribing at most four consecutive edges. [Comparison of complementary palettes](four-marks.md#a-triple-opposite-a-pair) and [a second local replacement](four-marks.md#removing-the-signs-from-two-triples) settle the two sources of signs separately.

[Only unit marks at fourteen](unit-fourteen.md#result) lowers the sufficient test to **fold 6 at price 20**. A first failure there has five through eight marked points. [Two classes at full points](unit-fourteen.md#two-medium-classes-at-full-points) can be deleted even for disjoint triangles. [Paying every unassigned unit](unit-fourteen.md#paying-all-unassigned-units) would leave five colors for a stable Kneser graph requiring six. Run `python3 -B unit_fourteen.py`.

[Every large center fits its weight at fourteen](no-surplus.md#theorem). Replacing the classes of size above 550 by stars leaves six to eight classes and one to three mark units. The [mixed matching table](no-surplus.md#mixed-prescriptions-on-twelve-points) simultaneously handles prescribed pairs, triples and quadruples with arbitrary extra losses. [Counting outside the possible centers](no-surplus.md#counting-away-from-the-possible-centers) bounds the two charges at the collision. Run `python3 -B mixed_matchings.py` and `leancap-run python3 -B no_surplus.py`.

[Hiding eighteen five-sets](paired-cycles.md#theorem) on a cycle at thirteen also works with fifteen and all extensions of any triple. [Counting overlaps after fixing six edges](paired-cycles.md#cycles-through-a-matching) improves the random-cycle bound of fourteen. At fourteen points [the large classes leave a mark unpaid](paired-cycles.md#leaving-only-ordinary-demand). Run `python3 -B paired_cycles.py`.

[A common pair down to 378 members](wide-thirteen.md#theorem) works for any intersecting family of five-sets on thirteen points. At a point of maximum degree a pair covers all but two exceptions, and covers all of them at diversity 11 through 37. [The high-diversity alternative](wide-thirteen.md#freedom-to-choose-a-triangle-center) allows any of three centers, with only one possible member outside the triangle. Run `python3 -B wide_thirteen.py`.

[A common triple down to 517 members](wide-fourteen.md#theorem) covers all but at most two exceptions of an intersecting five-family on fourteen points unless the family lies in a triangle. [Two different four-set covers](wide-fourteen.md#four-sets-covering-a-family-of-triples) force a third high degree where the individual shadow bounds leave room. Down to 503 members [a triangle can have only one outlier](wide-fourteen.md#near-a-triangle) in the high-diversity range. Run `leancap-run python3 -B wide_fourteen.py`.

[Seven weight profiles at fourteen](few-units.md#result) have **at most eight units and at most one double mark** in a first failure. [Grouping six-point blocks](few-units.md#six-point-blocks-of-unit-centers) bounds distinct unit centers of one-exception classes even with a further double mark. Run `python3 -B few_units.py`.

[Two restrictions at a triple mark](retained-fourteen.md#result) lower the largest residual weight at fourteen to **two**. A maximal intersecting five-family of size at most 550 on fourteen points retains [at most 409 sets](retained-fourteen.md#what-a-restriction-to-thirteen-can-retain) after deleting any point. [Counting again on twelve points](retained-fourteen.md#a-surplus-away-from-the-triple-mark) excludes a surplus away from the triple mark. [Splitting a prescription](retained-fourteen.md#a-cycle-for-the-remaining-classes) closes the other cases. Run `python3 -B retained_fourteen.py` with the matching checks below.

[Two surplus centers at fourteen](fourteen-centers.md#result) lower the largest residual mark to **three** at this order. In any saving, a group of at least two points with weights zero or one contains [at most one more large-class center than its weight](fourteen-centers.md#a-limit-on-centers-among-ordinary-points-and-unit-marks). Four classes larger than a triangle have [at most five surviving exceptions on some matching](fourteen-centers.md#four-large-classes-on-one-matching) on any twelve points. Run `python3 -B fourteen_centers.py` and the matching checks linked there.

[Six lists of exceptions](six-centers.md#a-matching-lemma) on twelve points can be reduced to five sites on one matching if each list has at most four entries or consists of extensions of a four-set with at most one further site meeting it in three points. With three lists one may add twelve arbitrary sites, or prescribe one matching edge and add two. [Four prescribed quadruples](six-centers.md#arbitrary-sites-beside-four-or-five-quadruples) allow eleven arbitrary sites, and five allow eight. At fourteen [a triple mark](six-centers.md#a-triple-mark-at-fourteen) leaves only four, five or six unit marks elsewhere. Run `leancap-run bash replay-six-centers.sh`.

[The graph on a common core](four-cores.md#theorem) requires two disjoint groups of three or more ordinary points, even at ten and eleven ordinary points. Within either group, pairs whose deletion loses just the same names as a singleton contain a three-edge star or a cycle. For each of these pairs some extending four-set avoids all remaining ordinary names in three marked columns. [Corrections at the pure pairs](four-cores.md#two-kinds-of-boundary-at-size-two) separate the parity calculation by common list.

[Restoring two real colors](four-palettes.md#theorem) forces at least $m-5$ ordinary names in any four-mark saving on $m+4$ points for $m\ge10$. For $m\ge12$ there are exactly $m-5$, and at least two ordinary classes each have three or more common points. [Changing the fillings at two pairs](four-palettes.md#local-replacement-at-two-pairs) uses the names already on the marked sites to prove the original boundary can be filled. [Prioritizing one list](four-palettes.md#the-pair-opposite-a-singleton) forces another list of maximum size.

[Four marks and the first varying column](four-signs.md#theorem) force some $m-2$ ordinary points to see $m-6$ chosen colors in any saving. This holds for $m\ge10$ and every choice of ordinary colors. [A change of sign](four-signs.md#detecting-a-change) determines the same list on all pairs of the fixed side. [Consistency at two pairs](four-signs.md#a-triple-and-a-pair) handles simultaneous changes on opposite sides. The next step treats a full palette on $m-2$ points unchanged by adding either omitted point separately.

[Three marked points at every order](three-marks.md#theorem) cost **$n-8+W$** for arbitrary nonnegative weights at base one. [One extra symbol](three-marks.md#one-extra-symbol) lets signs on disjoint four-sets with equal complement palettes fill the dual cells, contradicting parity. The argument includes the smaller orders with a short [core count](three-marks.md#the-last-two-palette-bounds). Run `python3 -B palette_growth.py`.

[An odd number of interlacing pairs](rainbow-pairs.md#theorem) gives a path between a pair and its reversal, with the same $m-8$ colors on the two sides. The only assumption on a proper five-set coloring on $m\ge12$ points is that every $m-3$ points see at most $m-8$ colors. [Dual cells of signed faces](rainbow-pairs.md#images-of-the-dual-cells) work in all ranks under local bounds. [Growth under point addition](palette-growth.md#theorem) proves those bounds at rank five. This gives another proof for one mark at $m\ge12$ and forces [a set of $m-3$ points seeing $m-7$ names](rainbow-pairs.md#consequence-for-three-marks) for three marks. Run `python3 -B palette_growth.py`.

[Two marked points at every order](two-marks.md#theorem) cost **$n-8+w_x+w_y$** at base one. [Four outside ordinary points](ordinary-pairs.md#theorem) force a common point on every nonempty family of exceptional triples at a pair, using [an odd cycle of four-sets](ordinary-pairs.md#the-odd-cycle-at-nine). [Pooling outside points](optimal-traces.md#theorem) works in every rank under arbitrary linear forest prescriptions. When each outside point misses all but one of the extra colors, a further point cannot share the palette. The [two-group version](optimal-traces.md#a-version-with-two-groups) forces disjoint deficient traces. Run the one-mark checks below and `python3 -B three_thirteen.py`.

[One marked point at every order](one-mark.md#theorem) costs **$n-8+w$** at base one, for arbitrary weight $w\ge0$. Equivalently, in any disjointness coloring of the five-sets of $m\ge9$ points, some $m-4$ points see at least $m-8$ names, even when the palette is unbounded. [Two complete edges](paired-edges.md#cube-lemma) give disjoint traces seeing all three names in their complements at every rank. [Paths on the final two blocks](one-mark.md#edges-and-paths-on-one-block) force the last neighboring pairs to agree. Run `python3 -B square_cube.py` and `python3 -B block_paths.py`.

[One weighted column on a cube](weighted-cube.md#theorem) permits an arbitrary weight on one of three outside points, raising the palette bound on grounds containing it by that weight. [Extending a path across a four-dimensional face](weighted-cube.md#extending-the-path-across-a-four-dimensional-face) handles the case with three names instead of two. For [two marked points](weighted-cube.md#consequence-for-two-marked-points) this gives the same lower bound of nine points in repeated blocks at an ordinary pair with no common point.

[Grouped stars](star-prices.md#result) reduce the sufficient fold to 21 from order 23, before excluding support four. [Independent sets with prescribed stars](star-prices.md#independence-with-designated-stars) apply to arbitrary graphs with repeated edges, including groups with the same center. [Already saturated sites](star-prices.md#saturated-sites-on-one-unit-layer) bound the excess when additional ordinary pairs force colors at a single marked point. Run `leancap-run python3 -B laminar.py` for the earlier 103 prices and the 15 grouped comparisons.

[Nested exceptions](laminar.md#result) reduce the sufficient fold to 21 at orders 25 through 36. [Uncrossing two lists](laminar.md#a-nesting-lemma-at-any-one-point) works at one specified point for arbitrary demands. Its transversal neighborhoods become nested or disjoint, and each block of colors is bounded by a single demand. [Grouped crossing costs](laminar.md#the-other-unit-layers) minimize the forced overlap on one marked layer at fixed group sizes.

[Simultaneously pricing all cheap deletions](deletion-prices.md#theorem) works for any cover with at most ten marked points. Designate classes with one, two or three exceptions, or with exceptions through a pair, triple or four-set. Given an upper bound on the weight of their distinct centers, [maximize any nonnegative discounts](deletion-prices.md#the-maximum-discount) over the allowable counts by `deletion_prices.py`. The input loss bounds hold at arbitrary residual weights.

[Sharp mixed-rank sums](cross-mixed.md#theorem) apply to any nonempty four-set family meeting every row of a list of pairs or triples with empty intersection and at least three or four rows. [Match disjoint candidates](cross-mixed.md#a-matching-on-a-bounded-ground) on a small ground, then average over disjoint outside sets of equal size to extend the result to every order. [Retaining the exception bound](cross-mixed.md#retaining-the-exception-bound) sharpens the ordinary restriction of a maximal five-family with one to four transversal pairs even when its exceptions disappear. Run `leancap-run python3 -B cross_mixed.py`.

[A sharp cross-intersection sum](cross-four.md#theorem) bounds two cross-intersecting families of four-sets on $n\ge12$ points, each with empty intersection and at least three members. The extremal example uses $1234,5678,1235$ and every four-set meeting them. A [blocked shift](cross-four.md#a-blocked-shift) splits the sum into two cross-intersecting triple problems and a residual count. This strengthens the one-pair bound for five-sets as soon as both endpoints have at least three exceptions. Run `python3 -B cross_four.py`.

[A fixed link and a shrinking ground](link.md#theorem) reduces all of rank five to **fold 26** at orders 14 through 36. A family with $g$ members in an arbitrary smaller ground loses [a sum of five shadows](link.md#the-price-of-an-original-link) from its original link at a point outside that ground. [Recursive deletion](link.md#two-uses-of-the-link-price) lowers the residual cap, then removes a class forced above the cap and charges its two contributions separately. Run `python3 -B link.py`.

[A largest mark of at most six](heavy.md#theorem) reduces all of rank five to the single fold $31$ at orders $14$ through $36$. [Repair with two traces](heavy.md#repair-with-two-four-sets) uses the price off their union to force enough common names on both traces to erase a mark. [Counting on two grounds](heavy.md#counting-on-two-different-grounds) charges a near-star for its exceptions only once across all sets through the heaviest point and all sets avoiding the near-star centers. Run `python3 -B heavy.py`.

[All folds at twelve points](twelve.md#theorem) gives price $4+W$ for base one and all nonnegative integer marks. [Charging diversity](twelve.md#how-many-exceptions-can-be-afforded) bounds the sum of the smallest exception counts by using a fixed total shortfall from star size. [Two stopping rules](twelve.md#two-ways-to-finish-a-deletion) let the proof leave either two or three arbitrary families.

[Two marks at thirteen](local-thirteen.md#a-local-alternative-with-arbitrarily-many-colors) proves price $5+W$ for arbitrary masses on at most two points. In any disjointness coloring of the five-sets of eleven points, eight points see four colors or two seven-sets covering the ground see three common colors. [Shadow counting](local-thirteen.md#why-a-finite-palette-suffices) removes the palette bound. Run `python3 -B local_thirteen.py` to replay the two [certificates](local-thirteen.md#certificate-specification) without a solver.

[Three marks at thirteen](three-thirteen.md#theorem) proves the same price up to support three. [A chain of swaps](three-thirteen.md#a-chain-of-swaps-in-all-ranks) links an exchange to its complement through Johnson triangles for any coloring of complementary $k$-sets by different colors with no rainbow triangle. [Three distinguished colors](three-thirteen.md#three-distinguished-colors-suffice-in-the-rainbow-case) handle the remaining branch at rank five. Run `python3 -B three_thirteen.py`.

[Ordered repair](repair.md#ordered-repair) transfers exceptional members to other intersecting classes when erasing a mark, with no increase in any individual loss. The order of transfers avoids paying twice at the same set. In particular a [single exception](repair.md#one-exception) at a marked center must consist entirely of points of at least that weight if no repair is possible.

[Six profiles at thirteen](large-thirteen.md#result) reduces the all-fold theorem there to $\chi_{11}(KG(13,5))=31$. The [exception groups](large-thirteen.md#the-cost-of-each-group-of-exceptions) of classes with at least 406 members admit a small list of charges. [Matching and cycle prescriptions](large-thirteen.md#hiding-exceptions-at-twelve) expose at least five smaller classes. Run `python3 -B large_thirteen.py`.

[All folds at thirteen points](thirteen.md#theorem) gives price $5+W$ for arbitrary marks. [Degree variance](thirteen.md#excluding-high-diversity) excludes diffuse families of size at least 384. [Splitting the shadow at two points](thirteen.md#forcing-two-or-three-frequent-points) and [greedy enumeration](thirteen.md#small-exception-lists) find a pair or triple contained in nearly every exception when the exception list is long. A [collision of centers](thirteen.md#spending-the-remaining-budget) then allows deletion of up to three classes using one matching. Run `python3 -B thirteen.py`.

[Perfect matching theorem](matching-cube.md#theorem) gives the full price $2d+2+W$ on $2k+2$ points for $2\le k\le5$, $1\le d\le k$, even after forbidding every set containing both endpoints of any pair in a fixed matching. [Cube orientations](matching-cube.md#from-a-coloring-to-signs) convert the lists to odd Boolean functions with a joint influence budget. [The sign inequality](matching-cube.md#proof-of-the-sign-inequality) bounds twice the mean absolute degree-five projection by total influence minus one on up to six bits. [The residual inequality](matching-cube.md#proof-of-the-residual-inequality) handles arbitrary point weights. This is a computation-free proof at twelve. The edge argument requires exactly one omitted pair. For larger even orders the retained sets become higher-dimensional cube faces.

[Four losses on every matching](cube-loss.md#theorem) gives **at least 17 arbitrary missing incidences** to save a name at twelve points for all marks. [Tilting the Fourier projection](cube-loss.md#a-tilted-sign-inequality) gives a strict numerical gap. The only exceptional test sign is [a degree-five monomial](cube-loss.md#the-monomial-case), controlled by the lattice of influences and Fourier coefficients.

[Five losses on every matching](five-losses.md#theorem) raise the bound to **21 arbitrary missing incidences** at twelve for all weights. [Two sign profiles](five-losses.md#two-finite-sign-inequalities) suffice for a stronger tilted inequality. At equality the only possible residual sign is a degree-five monomial, with constant color changes in its omitted coordinate. Run `leancap-run bash replay-five-losses.sh`.

[Six losses on every matching](six-losses.md#theorem) raise the all-weight lower bound to **25 arbitrary missing incidences**. [Comparing one color to the residual sign](six-losses.md#comparing-one-color-to-the-residual-sign) forces unit residual magnitudes. [Summing changes by direction](six-losses.md#summing-changes-by-direction) then leaves one collection whose derivative cannot be constant. Run `leancap-run bash replay-six-losses.sh`.

[Ten missing edges on the cube](hexagon.md#theorem) is the exact cost for three ordinary colors on the five-sets taking at most one endpoint of every pair of a perfect matching at twelve. Hence at least 42 sets are missed on the whole ground. [Minimizing at alternate vertices](hexagon.md#minimizing-at-alternate-vertices) leaves only ten free hexagon labels. Run `python3 -B hexagon.py`.

[Four colors incident to a square](square-cube.md#theorem) works for arbitrary edge labels on cubes of dimensions two through six when opposite vertex palettes are disjoint. [One arbitrary mark at a singleton](square-cube.md#the-price-with-one-marked-point) costs $5+w$ on $2k+3$ points at ranks two through five even after forbidding a matching on all ordinary points. At thirteen this also allows five arbitrary missing incidences. Run `python3 -B square_cube.py`.

[The seven-point obstruction at fourteen](seven-fourteen.md#the-local-problem) shows that a one-mark saving would force every seven ordinary points to see at most three chosen names, while sets taking at least three of the seven must use at least five. [Prescribing a triple](seven-fourteen.md#prescribing-an-outside-triple) splits a stable disjoint pair along a five-point path. Run `python3 -B seven_fourteen.py`.

[Six outside points](six-outside.md#theorem) proves for every $m\ge13$ that if each $m-4$ points sees at most $m-9$ names in a disjointness coloring of five-sets, then every $m-6$ points sees at most $m-10$. [Comparing two windows](six-outside.md#comparing-two-assignments) lets one cycle enforce both sets of color restrictions. [Propagation on six points](six-outside.md#propagation-on-the-six-points) would partition a complete graph of odd degree into triangles. This leaves the five-point complement for the [one-mark theorem in general](six-outside.md#consequence-for-one-marked-point).

[A pair with no common point](five-outside.md#result) reduces the last one-mark configuration at every order to a pair of outside points at which all inside points can be assigned a missing name. [Two cyclic orders](five-outside.md#labeling-the-ten-pairs) force any choice of common points at the ten pairs to be constant. [Moving the common point](five-outside.md#moving-a-point-to-the-outside) then contradicts the six-point argument. Exactly two assigned names repeat. [Removing all singleton points together](five-outside.md#removing-the-singleton-points-together) reduces both seven-point cases to the incident-square theorem.

[Four-point traces and a cube of signs](active-cube.md#result) force the two blocks to have sizes **four and five or five and five**. [Three outside points](active-cube.md#three-outside-points) give majority names on four-sets whose complements see all but two of the available names. [Eight facets against nine squares](active-cube.md#eight-facets-against-nine-squares) sends sign changes to a product of graphs and proves the obstruction by parity, without a finite certificate.

[Exchanging active four-sets](active-paths.md#two-points-make-the-disjointness-graph-bipartite) gives an ordered pair of distinct names invariant under local moves. A pair of points witnessing a move may change at every step. [One witness for all singleton names](active-paths.md#a-test-on-at-most-twelve-points) keeps the test on eleven or twelve points. [At nine block points](active-paths.md#deleting-a-free-name-at-nine-block-points) each of three names meets every compatible matching of ten points.

[One mark at fifteen](nine-blocks.md#one-mark-at-fifteen) costs **$7+w$** for every weight. At every order [both repeated blocks have size five](nine-blocks.md#theorem). [Comparing adjacent pairs](adjacent-pairs.md#theorem) uses a square with four outside points to make the repeated lists and exceptional names agree at nine block points. [Pairs missing a free name](nine-blocks.md#which-pairs-of-a-block-can-lose-a-free-name) force paths in the two blocks that leave room for one more prescription.

[One mark at fourteen](one-fourteen.md#theorem) proves that some nine points see five names in every disjointness coloring of the five-sets of thirteen points. The price with one marked point is $6+w$ at every weight $w$. [Two configurations](one-fourteen.md#two-configurations-of-exceptions) use stable paths to force two triples of intersection one if disjoint triples cannot occur. Run `python3 -B one_fourteen.py`.

[Two marks at fourteen](two-fourteen.md#theorem) gives the price $6+W$ for all weights on up to two points. [Projection on five names](two-fourteen.md#projection-on-five-actual-names) controls marked palettes of unbounded size by recording when a four-set misses any given four names. [Forcing an active triple](two-fourteen.md#four-cases) produces seven nine-point sets missing a name even if every stable pair must use a marked point. Run `python3 -B two_fourteen.py`.

[Chains on eleven points](chain-eleven.md#theorem) couple three colors seen on two seven-sets covering the ground, assuming every eight-set sees at most three colors. The graph of disjoint triples and four-sets whose complements see those colors has a component with disjoint four-sets. [Equality of three marked palettes](chain-eleven.md#consequence-for-three-marks-at-fourteen) thus forces some eight ordinary points to see four colors in any three-mark saving at fourteen. Run `python3 -B chain_eleven.py`.

[Seven ordinary points at fourteen](seven-traces.md#theorem) see at most three chosen names with three arbitrary marks in a saving. The [six missing-name words](seven-traces.md#a-test-involving-only-ordinary-sets) reduce to 21 maximal list systems. Run `leancap-run bash replay-seven-traces.sh`. At an eight-set seeing four names, [at least two outside ordinary points](seven-traces.md#exchanges-from-eight-points) each allow at most one exchange retaining the four names. If one allows two exchanges, neither of the others allows any.

[Two repeated names at any outside pair](eight-traces.md#a-forbidden-pattern-for-any-support) forbid every third name in the word, even with weight on all six outside points. Two ordinary deletions would otherwise release two names on a matching. With three marks a [linear forest for six triples](eight-traces.md#a-word-on-seven-positions) gives five cases on seven or eight positions. Run `leancap-run python3 -B six_triples.py`.

[Three marks at fourteen](three-fourteen.md#theorem) give price **$6+W$** for all masses on at most three points. [Complementary seven-sets](three-fourteen.md#recording-disjointness-on-seven-sets) encode disjointness after collapsing every name outside a fixed four to one symbol. Propagate that symbol only when adding ordinary points. Run `leancap-run python3 -B three_fourteen.py` for the five proofs and see the [full replay](three-fourteen.md#replay) for prerequisites.

[Four weighted columns](four-columns.md#theorem) force a rainbow Johnson triangle on the ten ordinary points for any saving at fourteen with four marks. For each fixed pair of names there must be a path to a complementary site using exchanges where one of the two six-sets misses at least one name. [Repetitions on a face](four-columns.md#at-most-two-names-on-a-three-dimensional-face) and [the parity of swaps](four-columns.md#finding-an-odd-cut-of-swaps) give a proof without enumeration.

[One matching at four marks](four-matching.md#theorem) suffices if each matched pair has active complement. At fourteen, two names cannot color all 32 transversals while both remain visible off each pair. [An order for the two steps](four-matching.md#paths-with-a-prescribed-first-step) makes an extra repeated name cancel even when opposite parallel edges lack a common witness triple.

[Counting a second incidence](forty.md#the-second-incidence) bounds the number of four-sets inducing exactly one edge using independent pairs through five-sets on the same ground. [Two stages of cloning](forty.md#two-stages-of-cloning) allow prices for a prescribed subset even when a global minimization must vary its size. The combination excludes all ten remaining profiles at order 40. Run `python3 -B forty.py`.

[Approximating a color by pairs](pair-approximation.md#lemma) shows that at 39 points a nonstar with no transversal pair either has size at most 9232 or has a point missed by at most 68 members. [Two counting rules](pair-approximation.md#two-counting-rules) control the number of covers of a graph from its edge count and maximum degree, and of a bounded-rank family from its number of transversal pairs. Run `python3 -B pair_approximation.py`.

[Buying pairs at 39 points](thirtynine.md#result) excludes all twelve remaining profiles at 39. We may add the extensions of selected pairs after applying the class bounds. This works whenever the remaining argument only counts incidences. Run `python3 -B thirtynine.py`.

[Pairs at both endpoints](thirtyeight.md#a-cheaper-list-of-pairs) covers a rank-five intersecting family at 38 points with pairs and individual members for a total price of at most 7516 at 1490 per pair. [Discounting four-sets with exactly one edge](thirtyeight.md#unit-mark-bills) lets the same graph argument work with several marks even when an extra copy of an edge could serve many demands. This eliminates all 18 remaining profiles there. Run `python3 -B thirtyeight.py`.

[Repeated traces at 37 points](thirtyseven.md#repeated-traces) lowers the pair price to 1300 with a per-class allowance of 6523. Three branches on uncovered edges force a frequent triple in any family of vertex covers when the edge count exceeds twice the maximum degree. [One pair instead of a whole exception list](thirtyseven.md#a-pair-in-place-of-an-entire-exception-list) handles the double mark and completes the 20 profiles at this order. Run `python3 -B thirtyseven.py`.

## Distance to saving a name

The [finite template theorem](robustness.md#a-finite-theorem-for-all-ranks) handles all fixed ranks and residues, unbounded point weights and arbitrary prescribed local losses up to a polynomial budget. It expresses the exact minimum total loss by a finite list of polynomials with bounded weight tests. The [small-residue evaluations](robustness.md#the-first-three-residues) include an eventual closed formula at residue one and a sharp leading coefficient at residue two. Run `python3 check_radius.py` for direct checks of the constructions. The [base-one constant at rank four](distance.md#theorem) is 27. Shrinking the general list to practical size remains open.

[Local palettes](neighborhoods.md#theorem) settle the twelve-point single-demand price for arbitrarily large weights on at most two points. The constraints force a common palette on two overlapping six-sets even if the total number of colors is unbounded. Run `python3 neighborhoods.py` for both statements and ranks two through five.

[Winding proof in all ranks](winding.md) replaces the finite local palette search. It forces a rainbow Johnson triangle on odd order and a shared two-color palette on even order. Thus arbitrary one- and two-point marks at order 2k+2 have exact price 4 plus their total for every rank k at least two. The finite searches remain regression checks.

[Sharp distance for classes of diversity at most three and triangle classes](triangle-radius.md) gives 27 for the unmarked restricted problem from ten points onwards. This also improves the unrestricted upper bound to 27 at residue three in every rank, in leading coefficient units. Run `python3 triangle_radius.py`.

[Rank-independent leading coefficient](radius-core.md) reduces residue r in every ambient rank to a finite optimization on (r+1)-sets with constraints on smaller traces. At residue three the [unrestricted rank-four theorem](distance.md#consequences-in-higher-ranks) evaluates the minimum for every input. Run `python3 radius_core.py` for the weight and order bounds.

[Completing small traces using the marks](outside-points.md#completing-traces-with-the-mark-units) assigns distinct outside points to the mark units. Its averaging bound recovers the smaller-trace constraints when the exterior losses are sparse. The [bound at order 39](outside-points.md#an-explicit-bound-at-rank-four) proves stabilization independently of the exact distance theorem. A finite marked palette need not automatically satisfy the acceptance constraints.

[Batch.lean](Batch.lean) proves the integer reduction behind simultaneous center deletion for all ranks. Run `lean Batch.lean`. The input hypotheses are the total surplus identity and the complementary-pair inequality. The output is a feasible smaller order and a pointwise admissible list of trimmed marks of exactly the required sum. The incidence counting, external extremal bounds and finite recursion in [five.md](five.md) remain outside this Lean theorem.

[Crossing-pair waste](five.md#crossing-pairs-at-one-mark) excludes isolated unit marks at 41 and 42. [Simultaneous crossing prices](five.md#several-simultaneous-unit-marks) eliminate all other residuals at both orders.

[Independent sets retained during cloning](radius-core.md#retaining-an-independent-set-in-the-price-calculation) leaves nine possible class profiles at order 19. Run `python3 pinned.py`.

[Endpoint deletion](endpoints.md) excludes all nine profiles. Run `python3 endpoints.py`.

[Independent sets seen from one vertex](neighborhood-price.md#result) excludes order eighteen as well, including its marked case. An [edge price using common neighbors](neighborhood-price.md#an-edge-price-with-common-neighbor-bounds) counts independent four-sets in any graph when each supplied edge carries an upper bound on its common neighborhood. This works with repeated edges and arbitrary orientations. Run `leancap-run python3 -B neighborhood_price.py`.

[The cost of sharing a triple](six.md) proves exact unmarked distances **30 at nine points and 27 at ten**, with no class restriction. Run `bash replay27.sh` for the finite checks. The same note includes all-order restricted results for diversity eight and for common triples. The search in `seek27.cpp` is heuristic.

[Exact loss at nine with all marks](marked-nine.md#theorem) gives **30** even for arbitrarily many mark units. The [short proof](marked-nine.md#zero-or-one-mark-unit) also recovers the unmarked theorem using just 24 final vertex-cover tests after generating the large families.

[Extending an equality pair](marked-nine.md#extending-an-equality-pair) gives a local obstruction for each individual miss of two colors covering 96 four-sets on nine points. Some triple outside that miss has a disjoint member in **each** color. At ten this forces at least 29 losses if two colors have at most one exception each at the only marked point, marked once.

[Exact loss at ten with all marks](marked-ten.md#theorem) gives **27** for every point-weight vector and hence every fold $4q-3$ there. [Selecting by residual demand](marked-ten.md#selecting-a-color-by-the-number-of-memberships-it-still-supplies) forces large families even after earlier colors have been paid. [The last color](marked-ten.md#one-and-two-units) reduces to vertex cover with a budget for repeated demands. Run `bash replay27.sh` for the full chain.

[Nonstars at ten](nonstar-ten.md#theorem) leave at least **29** losses at one mark and **28** at two units. The [restriction lemma](nonstar-ten.md#restriction-while-preserving-diversity) allows either test after restricting nonstars from a larger order. For any diversity threshold from one to four one can preserve that threshold by completing the restrictions.

[Four colors on eleven points](eleven.md#theorem) have maximum union **303**. The [large-family generator](eleven.md#all-large-nonstars) permits a transversal triple for the second family. [Finishing with two colors](eleven.md#finishing-with-two-unrestricted-colors) works on any remaining demand by vertex deletion to a bipartite graph. Run `leancap-run bash replay11.sh`.

[One-exception classes at eleven](high-eleven.md#proposition) limit a first failure to mass **one through three** at this order. [Two different centers](high-eleven.md#two-finite-tests) of size-101 classes plus two arbitrary colors leave at least 30 sets unserved in the unmarked case.

[Pricing the exceptions](signed-eleven.md#proposition) reduces the first failure at eleven to **one or two units**. At any order and rank a [collection of priced sets](signed-eleven.md#a-price-certificate-for-any-number-of-exceptions) can prove that no number of one-exception classes improves the total on that collection over the corresponding stars.

[One mark at eleven](one-eleven.md#theorem) gives **27**. The [partial placement bounds](one-eleven.md#bounds-during-placement) test degrees, pairs and the loss after relaxing one color to a star. Run `leancap-run bash replay11.sh` for the eleven-point checks.

[Two marks and the full eleven-point result](two-eleven.md#theorem) give exact loss **27** for every weighting. The [restoration test](two-eleven.md#restoring-two-exceptions) tracks all omitted sets when returning from stars to the original colors. This leaves orders **12–17** for the next reductions.

[Charging losses through a center](center-loss.md#theorem) reduces the mass to **at most three**. A [local palette inclusion](center-loss.md#a-forced-loss-at-each-neighbor) forces losses on the neighbors of an exception. The same losses disappear on deletion of the center. This bounds the number of Hilton–Milner classes there even with arbitrary losses elsewhere.

[Two mark units suffice](three-loss.md#theorem) for a first improvement below 27. [Recognizing transversals before restriction](three-loss.md#recognizing-a-transversal-before-restriction) recovers the pairs of a completed restriction if fewer than a pair's disjoint extensions are missing. [Five-point blocks](three-loss.md#what-a-pair-inside-five-points-forces) force colors with such a pair to contain a specified exception. Run `leancap-run bash replay-three.sh`.

[Retaining the original pairs](retained-pairs.md#theorem) preserves all five size bounds for a maximal nonstar intersecting four-family on **every restriction to at least nine points**. Each new transversal of a completion [costs a separate list of missing extensions](retained-pairs.md#charging-each-new-pair). With two retained pairs the cap is $K_m-\binom{m-7}2$ at every order. Run `leancap-run python3 -B retained_pairs.py`.

[Counting by the marked points present](pair-layers.md#result) reduces the ground after ordinary Hilton–Milner deletions to **at most 15, 14 and 13** points at masses zero, one and two respectively. [A bound from common outside nonneighbors](pair-layers.md#the-unmarked-stars-at-sixteen) counts independent four-sets for a union of stars with independent leaves. [The layer counts](pair-layers.md#how-far-can-the-pairs-cover) work with repeated edges. Run `leancap-run bash replay-layers.sh`.

[Edges at the neighbors of a mark](crossing-degree.md#theorem) improve the one-mark upper bound to **13 retained points**. A [partial degree sum](crossing-degree.md#a-degree-bound-for-independent-four-sets) controls both independent four-sets and [repeated charges on triples](crossing-degree.md#extra-forced-memberships). Run `leancap-run bash replay-crossing.sh`.

[Independent members of one class](independent-gain.md#theorem) improve the unmarked upper bound to **13 retained points** when ties maximize the number of Hilton–Milner classes. [Degree charges](independent-gain.md#allowances-and-charges) apply with zero through three retained pairs. Two cross-intersecting triple families on 10 through 13 points with empty intersections and at least three members each have [sharp sum at most $7r-22$](independent-gain.md#one-retained-pair). An [intersecting family of at least 25 ternary words of length four](independent-gain.md#four-disjoint-triangles-and-the-remaining-pair) fixes a coordinate. Run `leancap-run bash replay-independent.sh`.

[One mark unit suffices](two-loss.md#theorem) for any improvement below 27, including under the smaller-trace constraints. [A conflict graph on additional class memberships](two-loss.md#competing-for-the-remaining-sites) handles competing demands after paying all forced sites. [Returning deleted centers](two-loss.md#returning-the-ordinary-centers) tests whether every triple outside an exception can be served. Run `leancap-run bash replay-two.sh`.

[Putting ordinary centers back](returning-centers.md#theorem) forces **at least ten retained points**. [Following a missing payment](returning-centers.md#what-an-exception-requires) either gives full labels on all triples outside the internal exception or a larger complement at another center. At nine points [simultaneous completion](returning-centers.md#nine-points-with-three-regular-colors) preserves the required triples at several centers. Run `leancap-run bash replay-return.sh`.

[Four colors missing a site](center-graph.md#charging-a-site-to-four-classes) force a deficit there if too few of their members avoid it. For an improvement below 27 the [ordinary center graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers) is acyclic with independence number at most three. Thus deleting any number of ordinary Hilton–Milner centers and colors leaves loss **at most 29**, giving a direct proof of the ten-point cutoff.

[Restoring one of those points to ten](return-ten.md#theorem) forces **at least eleven retained points**. [Disjoint witnesses](return-ten.md#no-mark) restrict the list at every unpaid site even after completing a family. With [one mark](return-ten.md#one-mark), the last regular family must cover the entire remaining demand through the restored point when all exceptions are internal. Run `leancap-run bash replay-return-ten.sh`.

[Charging missing triples to deleted colors](return-eleven.md#theorem) forces **at least twelve retained points**. [Keeping two pools of possible sites](return-eleven.md#charging-unserved-triples-to-the-removed-colors) during two-color deletion bounds how many exterior colors a given shortfall on the retained ground would need. With one mark the [retained demand alone](return-eleven.md#one-marked-point) suffices. Run `leancap-run bash replay-return-eleven.sh`.

[Preserving an avoidance witness](retained-catalog.md#a-witness-survives-restriction) allows completion of an intersecting four-family with diversity at least two after restriction while keeping a member disjoint from a prescribed set, if at least six points outside it remain. The [lists of 278 and 721 large classes](retained-catalog.md#generating-the-lists) on twelve and thirteen points reach the last two colors for either mass. Generate with `leancap-run python3 -B large_eleven.py OUTPUT 81` or cutoff 90 for thirteen.

[Placing generators](retained-search.md#placing-a-completion-by-its-generators) and [discounting forced overlap](retained-search.md#discounting-overlap-with-a-future-class) rule out **all six rows**, completing the [rank-four proof](distance.md#lower-bound). Six unmarked tails at twelve admit a two-color deletion, but [none has two compatible regular completions](retained-search.md#replay). At thirteen without marks all 1194 graphs left after odd-cycle packing fail the two-color test. With one mark, six regular colors at twelve leave at least 33 losses. [Deleting one point](retained-search.md#deleting-a-point-before-placement) then forces four exceptions at every ordinary point for seven regular colors at thirteen losing at most 29. Run `leancap-run bash replay-retained.sh`.

[Saving two names costs exactly 70](two-savings.md#theorem) at every order from eight and all weights at fold $4q-3$. In a single saving below 27 any $h+e(X)+1$ colors need [at least 44 members outside $X$](two-savings.md#what-this-gives-for-a-single-saving) counted with multiplicity for $|X|=h\le n-8$. The [overlap count](two-savings.md#the-overlap-of-a-new-group-of-pairs-with-earlier-edges) minimizes four-sets hitting both a small fixed graph and an arbitrary prescribed number of edges. Run `leancap-run python3 -B two_savings.py`.

[Three marked points at order twelve](trace-bound.md#exact-price-for-three-marked-points) gives the exact single-demand price $4+W$ for arbitrary masses on at most three points. Pair lists force a common name. [Mixed triples](trace-bound.md#two-colors-cannot-cover-the-unmarked-sets) force a two-coloring of a graph containing an odd cycle if two names cover the ordinary slice. [Global palette equality](trace-bound.md#why-the-orientation-exists) excludes the remaining choices. Run `python3 -B trace_bound.py` for the paths, [six-trace regression](trace-bound.md#minimal-six-trace-obstruction-to-local-orientation-sufficiency) and orientation bound.

[Shared transversals](layers.md#an-exact-sum-of-matchings) price interchangeable colors on any bipartite conflict graph with unequal integer demands. [Deleting a mark](layers.md#erasing-a-mark-without-increasing-any-loss) preserves every individual loss when the opposite side fits the remaining colors. [A ten-point calculation](layers.md#a-marked-calculation-at-order-ten) raises a one-color bound of 15 to an exact 37 for fixed outer data. Run `python3 -B layers.py`. Distinct eligibility sets still require a joint allocation.
