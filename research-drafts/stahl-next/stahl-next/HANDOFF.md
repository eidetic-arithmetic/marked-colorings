# How much does one fewer color cost?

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

[Uniform matching completions](Trace-Completion.md#a-uniform-completion-lemma) give a direct proof of the three-trace step at mass nine. With three unreserved large classes and unit marks, [counting the triangles on unpaid points](Trace-Completion.md#one-more-center-with-arbitrarily-many-unpaid-units) forces four failures at each threshold 840, 672, 517 and 390 on the respective projections. Thus [at five units there are at most seven small classes and at six at most six](Trace-Completion.md#consequences-at-five-and-six-units) **when the surplus is three**. At equality with five units two marked centers must repeat. Test these together on the same thirteen points. Run `python3 -B trace_completion.py`.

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
At six there is also no
marked four-leaf class with all four leaves marked either.

**[Only five or six units at sixteen](Lower-Seven.md#theorem).**
After the [fold-six reduction](Lower-Units.md#theorem), the
[repeated-point argument](Lower-Seven.md#two-columns-with-a-repeated-point)
preserves the six common names in the presence of a seventh mark.
This excludes all seven-unit profiles by [three columns on ten points](Lower-Seven.md#three-columns-on-ten-points).
Run `python3 -B lower16_unit_profiles.py` and `python3 -B lower16_block.py`.
At five units every large class reserved at a mark has at most three
common points in its exceptions.

[Proof index](README.md) · [Wider program](../README.md) · [Separate size-four Lean audit](../stahl-four/README.md)

## Read first

[Wild bets for a breakthrough](Common-Realization-Handoff.md#wild-bets-for-a-breakthrough)
includes the [uniform completion audit](Trace-Completion.md#results-and-scope)
at `5039283ec` and the first reductions at `e8c049163`. The companion proves [one integer
test for all folds](Star-Quotient.md#one-optimization-for-every-fold-in-a-residue),
[reconstruction from pairs or a modular relation](Star-Quotient.md#a-pair-record-either-identifies-the-palette-or-leaves-a-modular-relation)
and [local descent on every small ground](Star-Quotient.md#a-local-descent-in-every-rank).
The [eleven-point argument](Five-Lift-Parity.md#theorem)
resolves the earlier five-unit question. For the unmarked second saving, the [support
threshold](Star-Quotient.md#a-support-threshold-for-the-second-saving)
gives 252 through fourteen and 243 thereafter when the total size
of the supporting rules is at most the ground size. Run `python3 -B support_loss.py`.

The [six-trace counterexample](Common-Realization-Handoff.md#six-traces-that-defeat-the-direct-transfer)
passes aggregate capacity and defeats the direct paired-defect
inequality. Run `python3 -B defect_example.py`. The [denominator
target](Common-Realization-Handoff.md#aim-for-the-sharp-leading-constant-in-denominator-growth)
asks how close the Walsh construction can come to one vertex
per count. The restricted loss and rank bounds are at `36d1a6205`.

[Stahl at five and the problem of common realization](Common-Realization-Handoff.md)
is the 26 December handoff essay. It gives the ten joint tests, the
remaining support cases at sixteen, a local obstruction to weighted
parity, and possible routes from the lower and upper ends to a
general rank descent. It also separates the robustness and denominator
questions from the affine price.

## Mass eight is impossible at sixteen

[The last budget](Lower-Mass-Eight.md#the-last-budget) combines the
five-class profile with the newer repair choices. Exactly five small
classes require [two of size at most 799 or at least four long large lists](Lower-Mass-Eight.md#a-general-five-class-obstruction).
Only masses **five through seven** remain at sixteen. For those
masses keep the same assignment of repairs when counting rank-four
losses. In particular try to protect more than one class against
four-extension assignments.

## Matching before payment at sixteen

The [second selection proof](Opposite-Repairs.md#matching-before-payment)
takes **any three** P or T classes, orienting triangles before paying
unreserved weights. This allows the pair to meet a triple. Use the
[standalone replay](trace-audit/README.md) for the unrestricted PT
table and the extension to four and five choices. In particular
[Sections 4–10](trace-audit/Trace-Audit.tex) force exactly five small
classes at mass eight. Combine this with [the unpaid unit](Lower-Paid.md#theorem)
and the [799-member class](Lower-Spread.md#theorem) when pricing
the three distinct excess centers.

## Joint first-failure tests

Neither [26](Upper-26.md#statement-and-notation) nor
[27](Upper-Layers.md#result-and-hypotheses) can be the first failure.
The [joint reduction](five.md#theorems) now leaves **$3n-8$ at fold 11
on 19 through 25 points** after [order eighteen](Eighteen.md#theorem).
The first-failure qualification matters.
Run `leancap-run python3 -B five.py`, `leancap-run bash replay-order26.sh`
and `leancap-run bash replay-order27.sh` with NumPy and python-sat 1.9.dev27.
At 26 the smallest of 4,880 margins is $1069520/10^7$ at six marks
including a double and 24 ordinary edges. At 27 the smallest
of 3,014 margins is $47574/10^7$ at eight marks and 43 ordinary edges.

At 25 keep the [triangle count shared by all restrictions](Upper-26.md#the-triangle-count-shared-by-all-restrictions)
and [the bonuses for lost edges](Upper-26.md#the-cost-of-exposed-endpoints).
Recompute the numerical caps and check each short-list exclusion.
The [eight-list comparison](Upper-26.md#at-most-eight-lists)
works down to order 22 for at most ten marks. The restrictions
on six unit marks after erasure below are specific to 26.

At the upper end keep the **same graph** in every restriction.
A handful of high degrees must both accommodate the large stars and
pay a [surcharge for edges outside the unhit points](Upper-Layers.md#counting-exposed-endpoints).
The [pair sums](Upper-Layers.md#sums-of-upper-and-lower-tails)
also price which colors disappear at both ends. For the next orders
keep the actual marked HM blocks together with these sums. The
[roster argument](Upper-Layers.md#the-finite-list-of-bounds) at
seven and eight marks uses ceilings specific to 27. In contrast
[the obstruction to two repeated centers and two ordinary pure classes](Upper-Layers.md#two-repeated-marked-centers)
applies from order fifteen at six through eight units.

## Short columns after erasing a unit

At 26 with six unit marks [neither $M_{40}$ nor $M_{43}$ can occur](Upper-Erasure.md#theorem).
The position of the erased point decides which [joint test](Upper-Erasure.md#locating-the-erased-point)
to run. A short column off one side need not have the erased
index. Its shared indexed name alone [protects the tested sites](Rainbow-Joint.md#four-ordinary-leaves-at-27).
Use `rainbow_joint25.py`, `rainbow_joint24.py` and `upper_damage.py` with
python-sat 1.9.dev27. The last script adds 180 cases and three
mixed traces. [The order-26 price](Upper-26.md#copies-assignments-and-the-six-unit-alternatives)
combines these exclusions with the four hard classes and degree counts.

## Distinguishing classes by their short lists

Use [the no-pair bounds](Upper-Triples.md#two-size-tests) for $n\ge23$.
At 26, a family of more than 3,320 members with no transversal pair
has a point missed by just three or four members, or a four-set
and one disjoint outlier among its exceptions. Price the classes
outside the short formats separately. With exactly one transversal
pair and at least four exceptions at both endpoints, the outside
links have empty intersections and [sharp sum](Upper-Triples.md#four-members-on-each-side)
$\binom N4-\binom{N-3}4-\binom{N-4}4+\binom{N-7}4+N-2$ on
$N=n-2\ge16$ points. The sum bound uses just cross-intersection,
empty cores and four or more members on each side.
Run `python3 -B upper_triples.py` and `python3 -B upper_four.py`.

Under the two short-list exclusions use [the sharper one-pair
estimate](Upper-Hard.md#theorem) instead. At 26 it reduces the
allowance beyond the pair from 2,198 to 1,961. It requires at
least five rows and no triple common to all but one in each of
the two links. Use `python3 -B upper_hard.py` for the 2,976 patterns.

## Higher savings and the marked price check

[Saving three or more names on four-sets](Multiple-Loss.md#theorem)
costs exactly the uncovered complete family on $6+h$ points when
$n\ge6+h$. Start with the third saving to bound simultaneous losses
after deleting several centers. Use the [ordinary-ground price](Multiple-Loss.md#two-safe-tests-on-the-pairs)
only with the true number of marked points. Giving marked forced
members no credit while charging for extra marked demand is invalid.
Run `python3 -B multiple_loss.py`.

The [corrected table](radius-core.md#residue-three) goes through 20.
The invalid all-point charge was used in the robustness reductions
with positive weights. It is absent from the [revised 70 proof](two-savings.md#reduction-for-the-theorem).
The 126 theorem bounds simultaneous exceptional payments there by
three. The 70 theorem gives the same [three exceptions](center-loss.md#restricting-the-other-classes)
for one saving. This closes weights five, four and [three](three-loss.md#what-survives-deletion)
under the corrected cutoffs. The [marked audit](Marked-Radius-Audit.md#original-and-retained-orders)
excludes two units at nineteen and treats the retained profiles
through original order twenty. This completes [27](distance.md#theorem).
Run `leancap-run bash replay-marked-radius.sh`. The separate five-loss proof and unmarked
orders do not need the disputed charge.

## Matching cubes with every pair weighted

At $2k+2$ points keep the sets choosing at most one point per pair.
For arbitrary marks and base demand $1\le d\le k$, the price is
$W+2d+2$ if $k\le4d+1$ or $2d+1\ge11(k+1)^{2/3}$. Add equal marks
to recover the uniform formula at all folds with this residue.

For small ranks start with [the two diagonals](paired-steps.md#the-two-diagonals-of-a-square).
Odd edge capacities save one unit on average per square. At equality
every grouped path must be shortest, [localizing the Fourier spectrum](paired-steps.md#rigidity-at-equality).
For large ranks use [random face centering](face-centering.md#theorem).
The two costs there are the absolute edge averages of an odd sum and
the excess influences of its summands. A [bounded vector field](face-centering.md#a-bounded-vector-field-for-one-sign)
converts a random restriction to a bound proportional to excess even
for signs very close to single coordinates. For **every fold through rank seven**, use the
[one-change path](monochromatic-steps.md#why-a-route-proves-the-price).
An alternating square has a diagonal saving two units because two
long diagonals would force the two sums of sizes to agree. On the
cube of signs, concatenate routes on disjoint coordinate sets. The
[replay](monochromatic-steps.md#a-finite-test) checks 10,956 and
175,909 additions in dimensions seven and eight. Can one always
find such a route with at most two directions left over? This
would prove every fold on $2k+2$ points in every rank.

## A bounded number of weighted pairs in arbitrary dimension

[The sparse weight theorem](sparse-directions.md#the-result) gives the
same marked price with up to $4d-O(\sqrt d)$ weighted pairs, independently
of the number of other pairs. On the full ground this allows twice that
many individual marks. The free directions map to trees. For any $l$
such maps, the [simultaneous collision lemma](sparse-directions.md#simultaneous-collisions)
gives a vertex with mean distance to its antipode strictly below
$\sqrt{2l}$, measured in the trees. Compare this with the savings on
[both slopes of a periodic grid](sparse-directions.md#using-both-diagonals-at-every-crossing).
The cost depends on the number of starts, so try to realize many forced
diagonal savings using very few starts.

### The first two weighted pairs

In all ranks on $2k+2$ points, the [matching price](two-weighted-pairs.md#theorem)
is exact for arbitrary weights on two matching pairs. For the full
ground put any four prescribed marks in those pairs. The key new
fact is a [cubical product calculation](two-weighted-pairs.md#two-square-counts-on-a-cube)
with no auxiliary orientation hypothesis. With three weighted pairs
two opposite palettes on a free layer may already coincide.

## Losing two names at rank five

The [second-saving bound](Second-Five.md#theorem) for up to four
marks tolerates five arbitrary missing payments. On any deletion
leaving at most four marks, the prescribed classes in
[the deletion test](Second-Five.md#simultaneous-deletion) must
together pay at least six times off the deleted points. This applies
even to repeated or disjoint exceptions. The remaining problem for
this bound begins at five marks and fourteen points.

## Choosing a repair at sixteen

In a first failure **every deficient four-set** has
[a five-extension option or at least two four-extension options](Lower-Options.md#theorem).
Without a five, [trim the cores](Lower-Active.md#assigning-just-the-necessary-incidences)
by assigning just $a_y$ occurrences at each point. There are
at least ten positive entries. The remaining row sizes are
$344$ with three empty cores or $444$ with four, where the
first case can arise by trimming one four to a triple. For eight
or nine positive entries, [opposite transversals](Lower-Active.md#a-matching-for-eight-or-nine-positive-entries)
force all singleton colors. Use the one omitted pair for
three-point traces. One may [avoid assigning
four-extension repairs to any one specified class](Lower-Options.md#assigning-the-repairs).
Coordinating the choices for many classes at once is open.

[Disjoint trimmed rows are impossible](Lower-High.md#theorem) for
both lists, with arbitrary weights. A forbidden row needs its own
sign on the faces it can occupy. [Both signs at once](Lower-High.md#the-ordinary-sites-and-the-row-symbols)
cost little because each side then avoids the row and has size
at most five minus the row size. This leaves ten positive entries,
or eleven for three fours with a single overlap. The crucial
problem with an overlap is parity of the weighted completions.

The [split-edge price](Lower-Split.md#theorem) requires just the
subtraces of sign changes, with four outside weights bounded by a
permutation of $2,1,1,1$. It works for every antipodal signing
on five pairs. Use `leancap-run python3 -B lower16_split.py` with
python-sat 1.9.dev27 for the 83 cases. A [replacement trace](Lower-Split.md#consequences-for-the-support)
handles a pair core crossing out of the ten points. This removes
the last $334$ profile.

## From a matching to a path

The [path price](Lower-Path.md#theorem) permits seven forbidden edges
in the ordinary eight-set at weights up to $2,1,1,1$ on the other
four points. A path has only [nine maximal traces](Lower-Path.md#using-the-path).
Look for an ordering with all their subtraces requiring the same
$3+e(X)$ names. Run `leancap-run python3 -B lower16_path.py`
with python-sat 1.9.dev27.

## Opposite transversals at sixteen

[At least two restrictions have empty core](Lower-Surplus.md#theorem)
at every deficient four-set, with arbitrary weights. Every such
four-set has a repair with four or five extensions.
The old three-triple exception is [impossible](Lower-Three-Blocks.md#twelve-retained-points).
With one empty core among the nonempty restrictions exactly two
cores have size greater than one. Use [the submodular bound](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing)
to locate the compulsory sites. On nine points the [complement of a
transversal](Lower-Single-Empty.md#three-larger-cores-give-a-matching)
is compulsory. This forces all singleton families at each outside
point on the other side. With eight points use [the sharp block
bounds](Lower-Blocks.md#theorem), at most 606 and no transversal pair.
In fact the [four plus four](Lower-Two-Fours.md#theorem) and
[three plus five](Lower-Three-Five.md#theorem) arguments exclude
eight positive entries. They move colors from neighboring sites
on independent sets. This avoids simultaneous conflicts when two
singleton families lose their centers. The last single-core case
has a point with two surplus singleton families. In a [four-cube of
choices](Lower-Surplus.md#exact-palettes-on-edges), a component
joining antipodes propagates complementary palettes around all four
outside columns. Run `leancap-run python3 -B lower16_surplus.py`.

## Moving a deficit to an unused point

With two larger cores the [eight-point argument](Lower-Two-Eight.md#theorem)
forces at least nine positive entries. Put the empty-core names and
the singleton names centered on those eight points in one list.
On a mixed triple their total contribution cannot exceed the weight,
by the demand on the opposite five-set. A short site with a
neighbor using an outside singleton color can [move to that singleton's
center](Lower-Two-Eight.md#recovery-using-a-neighboring-exception) and recover one
color. Make the moves on an independent set.

In a first failure [no entry is negative](Lower-Negative.md#disjoint-cores)
in the two-core case. A surplus at a single outside point would let
each split trace use at most one label. Adjacent labeled traces
agree. [Complementary palettes along an odd walk](Lower-Negative.md#an-odd-walk-costs-more-than-two-colors)
of free triples rule out many assignments. For the others test
all free traces together with the most frequent label. Run
`leancap-run python3 -B lower16_negative.py` with python-sat 1.9.dev27.
This leaves positive support nine or ten in this case.

## Size at most 799 at sixteen

A [four-set with four or more extensions](Lower-Extension.md#theorem)
can carry the additional demand on a deficient trace. Even with
[one repair chosen per trace](Lower-Nine.md#choosing-a-single-repair),
the resulting four-families need at least 126 erasures in
total to become intersecting. [At size 830](Lower-Extension.md#approximating-one-family)
there are at most twelve errors using a star or triangle, and
[at size 800](Lower-Eight-Hundred.md#theorem) at most thirteen for
a maximal class. Hence the [small class](Lower-Spread.md#theorem)
has size at most 799 and at most two transversal pairs.
Its trace disjointness graph has vertex cover number at least
$\lceil(1187-f)/25\rceil$ at size $f$. Preserve the same family
when comparing the two endpoints of each disjointness edge. The
hardest case is a class with no transversal pair. For records
with five extensions the [nine-point blocks](Lower-Nine.md#active-four-sets)
give a universal 70-deletion bound. A second transversal pair
reduces this to 15 and forces at least one repair with four extensions
if the small class has two such pairs.
Run `python3 -B lower16_extension.py` and
[the shadow checker](Lower-Eight-Hundred.md#from-58-exceptions-to-a-common-pair).

## Five small classes at sixteen

[At least five classes have size at most 936](Lower-Five.md#theorem)
in a minimum-mass first failure on sixteen points. [Covering nine
prescriptions by paths](Lower-Five.md#nine-prescriptions-on-thirteen-points)
lets one cycle absorb losses on two triples and seven four-sets.
This eliminates the previous case of exactly four small classes.
Run `python3 -B lower16_five.py`.

[Some mark must remain unpaid](Lower-Paid.md#theorem) when each
large class is assigned to a point of maximum degree. With exactly
five classes at most triangle size, the assignment leaves exactly
one unit unpaid and puts its three excesses at distinct points.
[At least 126 four-sets](Lower-Deficient.md#theorem) attain the trace
bound for maximal families at sixteen. The question is how the restrictions change on moving
the deletion from one four-set to the next.

## Joint loss after four deletions

For six units the [lower-layer audit](Verification-December26.md#any-four-names-cost-at-least-222-lower-incidences)
raises 107 to **222**. After retaining eleven ordinary points,
price the same two ordinary contributors on the one-mark columns
and the two-mark layer. This closes the thin margin on marked
stars. Run `python3 -B verification_december26.py`. The result
still needs the preferred choice at 27. At sixteen the
[four-list theorem](Lower-Four-Lists.md#theorem) allows an exchange
when all outside points must lie in a single remaining core.

## Names on a diagonal

For a product of graph layers, a homomorphism into a vertex-transitive
factor [transfers all loss bounds exactly](Diagonal-Loss.md#a-product-identity)
when demand comes from the source. At equality transport the same
named stars by changing a single row at a time. [Weighted pairs](Diagonal-Loss.md#which-pairs-are-forced)
give **360** in place of the local 180, and at least **361** after
four deletions from a minimum-mass first failure on six units at
sixteen. With no saving on the pair layer, constancy of the loss
vector says nothing about the triangle. Ten ordinary stars realize
that boundary. A spare letter restores transport.

## Opposite restrictions and repair lists

At **every open order** at least four classes admit [neither short
assignment](Opposite-Eight.md#theorem). More generally the total
positive excess over weights is at most $n-13$. Use any class with
at most four exceptions or a four-set in all but at most one
exception, regardless of size. The [explicit eight-list example](Opposite-Eight.md#the-eight-list-obstruction)
blocks a direct continuation of the seven-list proof even when every
list has a common triple. Charge [56 exceptional payments](Opposite-Eight.md#fifty-six-exceptional-payments)
to the classes that do not repair the twelve surviving points.
A fifth such payment by one class forces a further loss in original
size. The least margin is 830 at order 26. Run
`python3 -B opposite_eight.py` and `leancap-run bash replay-square-cover.sh`.
The next question is how many inexpensive classes must disappear
at once on thirteen surviving points.

At sixteen use [all shorter traces](Lower-Cores.md#theorem) before
choosing the repair lists. On twelve remaining points there are
at most $7+e(Y)$ nonempty restrictions. At equality **any four**
must supply at least ten memberships together on **every** matching.
The argument applies at arbitrary weights and uses the same names
across the opposite deletions.

Use the [joint choice of traces](Opposite-Repairs.md#choosing-the-traces-together)
and run `python3 -B trace_selection.py`. Choosing the last triangle in
an arbitrary order can leave a pair hitting a live triple. With four
eligible classes one can always select three fixed triples or at
least two triangles, then choose the centers together.

[Opposite repairs](Opposite-Repairs.md) forces at least three small classes at every order 16–27, and at least four at 16–18. [Mass nine is excluded at sixteen](Opposite-Repairs.md#mass-nine-is-impossible-at-sixteen), both nine units and a double with seven units. Together with the separate mass-ten exclusion this first gives mass at most eight there, now reduced to [seven](Lower-Mass-Eight.md#theorem). Here small means size at most the triangle size on the original ground. At sixteen with exactly four, all four obey the projection caps 874, 671, 516, 374 along the unreserved centers. The argument uses the sites containing all four deleted points to charge the lists repairing the complementary twelve. The caps rely on being able to select the three unreserved large classes alongside any one small class. The simultaneous test now covers two and three special choices. For any deletion of four points the [global count](Opposite-Repairs.md#a-bound-without-classifying-any-family) leaves at most five positive lists beyond the residual saving budget. At lower masses one still needs to force enough of the special traces or control more general lists.

For the mass-nine extension run `python3 -B two16.py` and `python3 -B nine16.py` (imports high16), and compile and run both `opposite_pairs.cpp` and `opposite_three.cpp` with `g++ -O3 -march=native`. Keep the earlier checks below.

Run `python3 -B four16.py` and `g++ -O3 -march=native seven_lists.cpp -o /tmp/seven-lists && /tmp/seven-lists`. The [tail calculation](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders) is included inline. The [eight-list argument](Opposite-Eight.md#paying-for-exceptions-twice) closes the three-small-class case at 19 through 26. Order 27 is [excluded separately](Upper-Layers.md#result-and-hypotheses).

## Unlimited triangles through order 27

[Triangle losses across all twelve orders](Triangle-Orders.md) proves the sharp 81 bound for stars and triangles with no triangle count limit, mass at most ten and at most one double. At sixteen, even just the classes of size at most 936 must discard at least 27, 22, 16, 21, 29 incidences respectively at masses 5–9 to fit individual stars or triangles. These are necessary bounds and do not establish existence at any mass. See the [three checks](Triangle-Orders.md#replay). What remains is to control how the discarded members of general intersecting families can repair the common deficit.

## Ten unit marks excluded at sixteen

[Simultaneous triangle losses](Sixteen-Triangles.md) excludes this pattern in a minimum-mass first failure. The four-class case uses the mixed loss test to force six long lists before estimating the individual small classes. Replay with `g++ -O3 triangle_sixteen.cpp -o /tmp/tri16 && /tmp/tri16` and `python3 -B ten16.py`. The four classes counted here are size classes, independent of the lower-layer remainder.

## Two additional tests across orders

[Simultaneous alternating triangles](Link-Packing.md#theorem) occur at the saving budget in nonstar intersecting families on partial domains at orders 24–27. Even universal trimming and overlap of the link witnesses are compatible. The construction fails coverage off a six-point set. Use the complementary restriction prices in any attempt to force a cheap repair.

[Switching two links](Link-Conflicts.md#theorem) uses the rank-four distance directly. For every equal-weight pair and every pairing fixing common entries, deletion of 26 individual slots still leaves opposite odd alternating walks based at the same slot. [The exposure inequality](Link-Conflicts.md#a-test-without-choosing-the-bijections) dispenses with the pairing. One single link requires vertex covers totaling at least 70. The unresolved step is to force one cheap repair from the available palette structure.

[Forty-four losses at twelve](Matching-44.md#theorem) improves the weighted lower bound from 42 to 44. The two conditional inequalities test actual loss locations as well. Run `python3 -B matching44.py` for the finite congruence step. The order-27 four-profile maxima are unchanged. Both results are necessary conditions and the sufficient interval below is unchanged.

## Earlier reductions after order 28

[Six units now force complete decoding](Lower-Six.md#four-residual-names-are-impossible-too) throughout orders 16–27, using the preferred saving at 27. Every trimming uses at least n−6 colors through the two-mark layer. [Deleting any four names now costs at least 107 lower incidences](../../../proof-discovery/Two-Mark-Loss.md#any-four-names-cost-at-least-107) with maximal surviving palettes, improving the [47-incidence bound](Lower-Six.md#every-four-names-cost-at-least-47-on-the-lower-layers). After three deletions costing h, each fourth name occurs on at least 107−h lower sites at or below demand. The new inputs are [180 deficits on two-mark sites alone](../../../proof-discovery/Two-Mark-Loss.md#theorem) for nine colors on ten ordinary points and a second ordinary contributor at eleven. Run `python3 lower_six.py`, `python3 four_remainder.py` and `python3 -B ../../../proof-discovery/check_two_mark.py`. The remaining problem at six units is the full decoded system, including the simultaneous tight-site constraints. The earlier nonempty remainder alternatives below are superseded for these orders.

[Two disjoint exceptional pairs](Intersecting-Bad.md#three-marks-without-the-top-layer) exclude a six-name remainder after degree-three extraction with six units at orders 18–27. Run `python3 intersecting_bad.py` for the core check. [Five names left](Intersecting-Bad.md#rigidity-with-five-names-left) force complementary orientations across disjoint exceptional pairs. The four- and five-name alternatives are now excluded above.

[Twenty colors cannot carry the lower layers at 27](Common-Realization.md#twenty-colors-cannot-carry-the-lower-layers-at-27) with six units. In every trimming, at least 21 of 24 names serve sites with at most two marks. Thus degree-three decoding recovers every name. [Replay](remainder27.py) checks the price and shadow calculations. The empty remainder still requires excluding the decoded record itself. [Two disjoint large deletion palettes](Common-Realization.md#two-disjoint-large-deletion-palettes) also bound the residual price by five at 25 and 26 with six units.

[Arithmetic of common realization](Common-Realization.md#exact-decoding) reconstructs trimmed supports from joint counts through four sites. At degree three, with at least eight ordinary points, six units leave an intersecting remainder and six marks with a double leave a bipartite one. [Seven units](Common-Realization.md#the-remaining-graph-and-a-price-for-odd-cycles) forbid odd cycles shorter than nine and force exact saturation at nine. [Replay](common_realization.py) covers local reconstruction and price tests. The unresolved step is to force expensive remainders for all lower-layer realizations.

[Proper column selection](Column-Selection.md#a-simultaneous-lower-bound) turns full coverage of at least m−6 unit columns into a rank-four loss bound with no conflict estimates. [Simultaneous deletion](Column-Selection.md#deleting-classes-on-the-ordinary-ground) strengthens the four-column test at 27 with six units to eleven ordinary classes with five HM, and gives two- and three-column tests. The missing implication is to force enough additional low-use colors on the same columns.

[Full coverage and stronger complementary ceilings](Pooled-Links.md#a-simultaneous-barrier-with-full-coverage) still permit at least $\binom{n-5}3$ losses for every ordinary triple at one name above the saving budget. [The nonstar comparison](Pooled-Links.md#what-the-nonstar-hypothesis-forces) counts forced changes but leaves their simultaneous retention open.

[Pooling three ordinary links](Pooled-Links.md#a-triple-with-a-two-color-deficit) forces 70 deficits against demand $2+e(A)$ even after keeping all repeated names and any intersecting subfamily per single name and anchor. [Arbitrary anchor sets](Pooled-Links.md#general-theorem) also allow unequal weights and fresh families. The open step is to control monochromatic extensions and conflict losses simultaneously.

[Order 28 cannot be the first failure](ORDER28.md#theorem). That step left orders 16–27. [Shared crossing costs](ORDER28.md#a-local-inequality-with-a-global-cost) bound the sum of local excesses by the classes that can supply them. [Saturation](ORDER28.md#saturation-with-the-actual-number-of-single-hits) and [ordinary star packing](ORDER28.md#ordinary-star-packing) give 936 positive integer certificates. Run `leancap-run python3 -B check28.py`, `test28.py` and `audit28.py`. This is a first-failure reduction, so smaller orders still matter.

[Joint rainbow palettes](Rainbow-Joint.md#proof) test both sides with the same names. [Five unit marks](Rainbow-Joint.md#order-24-with-five-units) are excluded at 24–26 and [all five-mark patterns](Rainbow-Joint.md#all-five-mark-first-failures-at-26) at 26 in the minimum-mass reduction. At 27 with six units, exclude [three marked and one ordinary leaf](Rainbow-Joint.md#erased-centers-on-21-ordinary-points) and [four ordinary leaves](Rainbow-Joint.md#four-ordinary-leaves-at-27) at a marked center. The four-exception bound at a split also transfers. Replay with python-sat 1.9.dev27 using `rainbow_joint25.py`, `rainbow_joint24.py`, `rainbow_double26.py`, `rainbow_damage.py`. The 239 finite contradictions use separate propagation checks. The remaining challenge is to force an erasure or a joint palette contradiction without any four-leaf class.

[Ten unit marks](Ten-Units.md) force at most $n-8$ Hilton–Milner classes throughout orders 16–27. [Six exact prices](ten27.txt) exclude ten marks at order 27. [Palette and deletion compatibility](Coexistence.md) excludes four further patterns at 27, including [the last double](Coexistence.md#exclusion-with-a-marked-hm-center). This leaves **six, seven or eight unit marks** for the [common degree argument at 27](Upper-Layers.md#result-and-hypotheses). [Common palettes and repeated centers](Unit-Blocks.md#uniform-bounds-in-all-twelve-orders) give $u-k\le n-14$ for seven and eight units throughout orders 16–27. [Four columns on nine points](Fourteen-Columns.md) also give the six-unit bound $u-k\le n-14$ in the preferred saving. [The marked HM branch at six units](Fourteen-Columns.md#the-marked-hm-branch-at-six-units-is-impossible-at-27) is excluded at 27. The preferred HM ceilings at 27 for six, seven and eight units are respectively **13, 15 and 16**. [Actual facet overlap](Facet-Overlap.md) forces four common names at repeated pure sites with six units at orders 24–27. At 26–27 [even a single pure name](Facet-Overlap.md#even-one-pure-exception-forces-overlap-at-26-and-27) forces four shared names on each neighboring facet. At 27 at most one pure site repeats. [The crossing inequality on arbitrary layers](Shared-Crossings.md) also gives a separate joint deletion test on the actual incidences.

These earlier order-27 replays now form the prerequisites stage of [replay-order27.sh](replay-order27.sh).

```sh
for test in check_ten27.py check_nine27.py check_eight_double27.py check_seven_double27.py check_six_no_hm27.py check_six_core27.py four_profiles27.py unit_profiles27.py all_unit_blocks.py six_witness.py check_six_unit.py check_two_repeats.py
do
    python3 -B "$test" || exit 1
done
```

### Earlier search at 27

The [common graph calculation](Upper-Layers.md#linking-the-layers) now resolves the problem described below.

Use [the new table](Unit-Blocks.md#uniform-bounds-in-all-twelve-orders) in future price searches. The [two columns](Unit-Blocks.md#the-two-columns-on-thirteen-points) exclude both eight-unit peaks after deleting down to thirteen. The [four-column test](Fourteen-Columns.md#the-bound) treats the nine-point complement. At 27 with six units only the no-marked-center branch remains. Pure exceptions can destroy the common facet palette, so the 36 new rows cannot be reused directly. [Deletion on arbitrary columns](Fourteen-Columns.md#without-a-common-palette) still applies. The no-split trace-zero relaxation at 34 ordinary edges and excess 4 still gave negative numerical margins when tested separately with at most eleven ordinary four- or five-leaf stars or at most seven marked stars with marked leaves and triangles with at least two marks combined. These are exploratory tests, not certificates. A further argument must account for which marks the omitted stars use and the overlap of the actual palettes. With no marked center the common palette is forced at minimum absence, but additional absent colors must be allowed. The [common incidence constraint](Coexistence.md#a-common-incidence-constraint) forces colors with no one-mark members when its right side is positive. Price these against the upper layers, retaining pair surcharges. The exact six-name argument used tightness at a double and does not automatically transfer. At six marks [the palette bound](Coexistence.md#a-common-palette-and-the-ordinary-cycle) also applies without a double. At 27 two repeated pure sites are impossible even if one repeat uses a common center. At six units at 27 use the four-exception bound at a split by the joint erasure proof.

Start with [the table format](ORDER28.md#certificate-and-replay) and [the optional search](ORDER28.md#additional-checks-and-search). At 27 there are only 21 ordinary points with six marks. With six units exclude both $M_{40}$ and $M_{43}$ by the joint proof above. Keep the older checker intact for the separately closed double branch. Split traces restrict mixed lists, but an entirely ordinary trace is not mixed. Keep the two seven-mark branches separate. The next question is whether entire lists of local edge counts can be priced against one common allocation across all marks.

## Session 1 — The universal loss is 27

[The exact theorem and proof](distance.md#theorem) settle the first
question. With $n-7+W$ intersecting four-families and demand
$1+e(S)$, every weighting has minimum loss **35 at eight, 30 at
nine and 27 at every order from ten**. The three disjoint triple
majorities at ten are extremal. This gives tolerance 26 at every
fold and the [sharp residue-three coefficient in all higher ranks](distance.md#consequences-in-higher-ranks).

Run `leancap-run bash replay-distance.sh` from this folder to
[replay the proof in four stages](distance.md#replay). The stages
can also be run separately. The last stage includes both retained
grounds and checks the marked row at twelve before using it at thirteen.

Here is how the contradiction works. A first improvement over 27
would require [at most one mark unit](two-loss.md#theorem) and
order 12 to 17. This works for the constrained minimum too.

Break remaining ties without marks by maximizing the number of
Hilton–Milner classes. After dropping the ordinary Hilton–Milner
centers and their classes, **only twelve or thirteen points remain**.
The [lower bound](return-eleven.md#theorem) works for both weights.
The upper bounds use [independent members](independent-gain.md#theorem)
without marks and [crossing charges](crossing-degree.md#theorem)
with one mark.
Each removed class with an internal exception
adds exactly one loss to the restriction. These exceptions are
distinct even with a mark. The [graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers)
pointing from each center to
the others in its exception is acyclic, with independence number at
most three. Thus **any such deletion leaves loss at most 29**.
Replay with `leancap-run bash replay-layers.sh`, `leancap-run bash replay-crossing.sh`,
`leancap-run bash replay-independent.sh`, `leancap-run bash replay-two.sh`,
`leancap-run bash replay-return-ten.sh`
and `leancap-run bash replay-return-eleven.sh`.

For a stronger deletion test, [saving two colors costs exactly 70](two-savings.md#theorem)
at every order and all weights. At one saving with loss $D\le26$,
any $e_x+2$ colors need at least $70-D+D_x$ exceptions at $x$ in
total. Thus three-leaf stars have different ordinary centers.
Triangle vertices have $\binom{n-3}2$ exceptions each and may
coincide. On a [four-set missed by four colors](center-graph.md#charging-a-site-to-four-classes)
with too few members disjoint from it, a loss is unavoidable.
The [edge overlap table](two-savings.md#the-overlap-of-a-new-group-of-pairs-with-earlier-edges)
uses every previous edge, even if the previous classes are unknown.
Replay `leancap-run python3 -B two_savings.py`.

[Independent triples in nonneighborhoods](neighborhood-price.md#an-edge-price-with-common-neighbor-bounds)
exclude order eighteen. A [degree version](crossing-degree.md#a-degree-bound-for-independent-four-sets)
allows a partial degree sum as input. At one mark it works together
with a [count of ordinary edges meeting the neighbors of the mark](crossing-degree.md#extra-forced-memberships).

Without marks, [Zhang's second-largest size](independent-gain.md#no-retained-pair)
applies to a maximal completion with no pair. If the completion
acquires a pair, use the separate missing-extension bound. For
[one](independent-gain.md#one-retained-pair) or [two](independent-gain.md#two-retained-pairs)
retained pairs the first size gap forces two private exceptions.
This prices independent members by the degrees of their points.
The [last graph at fourteen](independent-gain.md#four-disjoint-triangles-and-the-remaining-pair)
uses stability on four triples.

For the remaining orders the [large-family lists](retained-catalog.md#generating-the-lists)
reach the last two colors by largest residual gain. Use cutoffs
81 at twelve and 90 at thirteen. The [overlap of two classes with
three pairs each](retained-catalog.md#how-far-the-large-lists-have-to-reach)
is needed to justify both cutoffs without marks. At a marked
Hilton–Milner center [preserve a member outside its five points](retained-catalog.md#a-witness-survives-restriction)
in every other completion. The size bounds alone do not impose
this. In a placement, pay the extensions of a forced pair or
triple as soon as its last point is placed.

The [regular completion test](retained-search.md#replay) excludes
**all six rows**. Run `leancap-run bash replay-retained.sh`.
On thirteen points the unmarked row leaves 1194 graphs after
packing odd cycles. None passes the two-color deletion test.
With one mark six regular colors at twelve lose at least 33
units. Hence seven regular colors at thirteen losing at most 29
need [four exceptions off every ordinary point](retained-search.md#deleting-a-point-before-placement).
In a partial placement the
[overlap discount](retained-search.md#discounting-overlap-with-a-future-class)
uses only the forced pairs, the preceding gain and its support.

[Losses through a center](center-loss.md#theorem) exclude masses
four and five. [Forced overlaps](three-loss.md#theorem) also
exclude three units. Each ordinary point centers at most one Hilton–Milner
class and each marked point at most its weight. Drop all ordinary
centers together, paying at most one loss apiece. The
[restriction lemma](nonstar-ten.md#restriction-while-preserving-diversity)
preserves both size bounds on the smaller ground. A pair transversal
of the completion is [already present before deletion](three-loss.md#recognizing-a-transversal-before-restriction)
when the size gap is small. At any size use the [original pairs in
the restriction](retained-pairs.md#theorem) for both the size cap
and the count of forced members. If a pair lies in a block made of a center
and its exception, its class must pay the exception too. At two units
the [joint conflict graph](two-loss.md#competing-for-the-remaining-sites)
reserves the compulsory members of every class, then prices all
its remaining choices together. On the smallest remaining ground
the [triple test](two-loss.md#returning-the-ordinary-centers)
returns the deleted points. Each core exception needs all disjoint
triples to be supported by the remaining classes unless another
exception is spent outside. [Following a missing payment](returning-centers.md#what-an-exception-requires)
leads to a larger complement with all triples supplied. At nine the
[triples can be preserved simultaneously](returning-centers.md#nine-points-with-three-regular-colors)
when completing the remaining families. At ten, the first failure
of this argument is a complementary pair of triples in the six-set
outside one exception. Both may be served by the same color at the
same exterior point. [Restore that point](return-ten.md#what-one-center-pays)
and keep both payments. Without marks the [disjoint witnesses](return-ten.md#no-mark)
for the other colors are decisive. With a mark, keep all demands
at the returned point mandatory once the external case is excluded.

On eleven retained points, [pools for two actual colors](return-eleven.md#charging-unserved-triples-to-the-removed-colors)
preserve the obstruction after completing the first two. A triple
that no remaining color can serve at a removed center costs a
separate external exception whenever it misses the internal one.
This rules out all six unmarked pairs surviving two-color deletion.
With one mark even loss 29 fails on the retained ground alone.

At eleven, [two separate bounds](two-eleven.md#keeping-two-different-bounds-after-removal)
force a large prefix even when the relief from replacing colors by
stars would make the last step too small for the [list of 293
types](eleven.md#all-large-nonstars). When both marks cancel,
[restore the exceptions](two-eleven.md#restoring-two-exceptions)
individually before testing pairs. This works even when one of the
two exceptions lies at a site omitted by the other class.

The [unmarked two-color test](eleven.md#finishing-with-two-unrestricted-colors)
permits repeated demands. The [price certificate](signed-eleven.md#a-price-certificate-for-any-number-of-exceptions)
can rule out all restorations at once. The [reversed-layer
rule](layers.md#an-exact-sum-of-matchings) and the [ordered
repair rule](repair.md#ordered-repair) preserve individual losses.

For a first improvement minimize on smaller inputs. To lift to
specified larger orders remember the [smaller-trace conditions](outside-points.md#finite-order-and-the-leading-coefficient).
Taking the original palette on all points in the reverse bound does
not check them. The [mark-unit injection](outside-points.md#completing-traces-with-the-mark-units)
proves equality with the constrained table from order 39 and
explains how to use the number of losses away from the retained
points. The [unrestricted lower bound](distance.md#consequences-in-higher-ranks) now gives equality at every order using the zero-mark constructions.

Replay with `leancap-run bash replay27.sh`, `leancap-run bash replay11.sh`,
`leancap-run bash replay-three.sh` and `python3 -B layers.py`. For a witness
save all families, check intersection within each and report the full
deficit histogram. A heuristic miss in `seek27.cpp` gives no lower bound.

## Session 2 — The last Stahl residue at rank five

Prove the price $qn-8$ for fold $5q-4$, or find a saving. Read
[five.md](five.md#theorems) and the first-failure qualification below.
By [the exclusion of triple marks](no-triple.md#theorem) and
[the order-26 calculation](Upper-26.md#statement-and-notation), the joint test
after [orders sixteen](Five-Lift-Parity.md#theorem),
[seventeen](Seventeen.md#theorem) and [eighteen](Eighteen.md#theorem) is
**$\chi_{11}(KG(n,5))=3n-8$ for $19\le n\le25$**.
Every residual weight is one or two at a marked point.
[Block deletions](mass-ten.md#theorem) leave total weight
at most ten. [With a double](double-ten.md#result) the bound
is nine. [Two doubles force four units](three-doubles.md#theorem)
and no double can pay for a Hilton–Milner class or a list
with four common points. [On five marked points](heavier-five.md#theorem) it is six.
The [two lists at a double](double-lists.md#result) argument uses a
[four-mark price with complementary omissions](opposite-column.md#theorem).
The useful split at the upper limit is between
[units shared by two blocks](across-blocks.md#the-shared-point)
and [nearly tight counts on eighteen points](surplus-degrees.md#a-degree-obstruction).
[All folds at fifteen](unpaid-fifteen.md#theorem) now hold.
[Counting long lists before deleting them](paid-centers.md#counting-long-lists-before-deleting-them)
works across the interval. Keep the classes paying for a mark
in the size count until its point goes. A class with at least
three exceptions through a four-set costs extra at every
intermediate restriction, limiting later losses. Run
`leancap-run python3 -B paid_centers.py`. For weight three
[separating the two-exception classes](triple-mass.md#using-the-two-charges-together)
leaves mass seven through nine. [Counting companions at
repeated centers](triple-units.md#repeated-centers-and-companions)
forces all other marks to be units. At mass nine
[moving centers among seven marks](seven-centers.md#result)
forces exactly one unit Hilton–Milner center and at least
four more units assigned classes with a common four-set of
exceptions. [Three simultaneous repairs](seven-three.md#result)
exclude mass nine. Thus the final two patterns with a
triple mark are $3,1^4$ at 18–26 and $3,1^5$ at 19–30.
The [directed transfer](joint-repair.md#choosing-the-names)
handles repeated ordinary traces. For six marked points,
[a unit Hilton–Milner center](six-traces.md#result) can be
obtained at the same weights, leaving at most one further
unit assigned a class with four common points in its
exceptions. At 19 this further assignment is necessary.
The proof treats [distinct traces](distinct-traces.md#result),
[repeated traces](equal-traces.md#result) and
[traces through other centers](internal-units.md#result).
[The same comparisons](unit-columns.md#six-marks) limit
four-leaf classes with an ordinary leaf to two unit centers
also for six units or a double and five units at $n\ge17$.
For general support $z$, [erasing down to three marks](unit-columns.md#erasure-down-to-three-marks)
bounds the number of units with four ordinary leaves by $z-4$.
Leaving four marks changes the comparison. In
[the four-mark notation](four-signs.md#palettes) a column
opposite the other three marks has room for $p+2+w_i$ names.
At a common $p$-list one extra name on the single-mark side
fills that allowance exactly. The contradiction using any
opposite triple in the three-mark proof therefore stops here.
[Two exceptions at a unit](two-exception-units.md#result) force
both sites to be ordinary and limit these centers to one,
apart from the four-common-point case at six marks. The
[extra sign for a missing ordinary site](ordinary-holes.md#a-separate-symbol-for-a-missing-site)
works whenever there is room in the total dimension count.
[Grouping two short lists](two-short-lists.md#applying-the-result-to-unit-centers)
extends the bound to three exceptions above triangle size from
order twenty. [Paying for these classes](no-triple.md#four-more-assignments-suffice)
costs at most four more units and excludes both triple-mark
patterns. Run `leancap-run python3 -B triple_mass.py`,
`leancap-run python3 -B triple_units.py` and
`leancap-run python3 -B no_triple.py`. The next question is
whether one can similarly eliminate doubles. At six marks
with a double, a unit Hilton–Milner center again leaves at
most one other unit with a short list as above.
The most useful alternatives at
fifteen are [short lists without a common triple](short-tails.md#theorem)
and [assigning the unpaid marks](unpaid-fifteen.md#assigning-the-unpaid-marks).
The latter replaces a marked problem by an ordinary one with
specified sets that a cycle must hit.

For six through nine positive points, at most one, two, three or
four distinct units respectively can center Hilton–Milner
classes. Use [two columns](two-hm.md#theorem), [the extra name
off a six-point block](triangle-omissions.md#seven-positive-points),
[the price without two complementary pairs](missing-pair.md#eight-positive-points)
and [a shortened column or two blocks](nine-centers.md#five-centers).
These use the four-mark proof after erasing marked
centers, with specific marked sites allowed to be missing.

The minimum-mass reduction forces the largest mark to be at most
three. [The first step](heavy.md#theorem) reaches six. [Above triangle size](heavy.md#two-four-sets-suffice-above-triangle-size)
two four-sets cover all exceptions at a center from fifteen through
thirty-six. Their common palette [repairs a heavy mark](heavy.md#repair-with-two-four-sets).
The [two incidence counts](heavy.md#counting-on-two-different-grounds)
use both the full link at the heaviest mark and all five-sets off
the other centers. [Keeping the full link](link.md#the-price-of-an-original-link)
as other centers are deleted gives the next step. Two profiles
at seventeen and eighteen require one more deletion using the
[shadow on eleven points](link.md#the-last-two-cases). Replay
`python3 -B link.py`. [Sorting the other centers minus the marks](sorted-link.md#pricing-the-original-link-after-sorting)
keeps the full link and enlarges the smaller ground by the mass
off the chosen point. Combined with [cheap deletions](sorted-link.md#two-types-of-cheap-deletion)
this removes weight five at 16 through 22. Run
`leancap-run python3 -B sorted_link.py`.

[Grouped stars](star-prices.md#result) lower the sufficient fold
to **21 for orders 23 through 31**. [Pricing ordinary degrees](thirtysix.md#result)
excludes 36 as a first failure and [counting ordinary exceptions](thirtyfive.md#result)
excludes 35. [Charging triangles](thirtyfour.md#result) excludes 34 and [counting additional payments](thirtythree.md#result) excludes 33. [Pricing the ordinary restrictions](thirtytwo.md#result) excludes 32. [Using pairs of marks](thirtyone.md#result) excludes 31. [Pricing their overlap](thirty.md#result) excludes 30. [Combining the deletion tests](twentynine.md#result) excludes 29. At 14 the [two surplus centers](fourteen-centers.md#result)
give fold 16, and [two successive restrictions](retained-fourteen.md#result)
give fold 11. The [double-mark exclusion](unit-fourteen.md#result)
gives fold 6, with price 20. [Assigning the last units](fourteen.md#theorem) proves this price. Four large classes at once
can be [hidden on a matching](fourteen-centers.md#four-large-classes-on-one-matching)
down to five exceptions. In fact [six lists](six-centers.md#a-matching-lemma)
fit the same limit. A triple mark would leave four through six
unit marks elsewhere. To finish the 24 cases, a
[retained charge of 86](retained-fourteen.md#what-a-restriction-to-thirteen-can-retain)
on thirteen points works together with the demand on twelve.
When prescribing four triples and four quadruples on a cycle,
[split one triple](retained-fourteen.md#a-cycle-for-the-remaining-classes)
into its two sites. Run `leancap-run bash replay-six-centers.sh`
and `python3 -B retained_fourteen.py`. [Seven weight profiles](few-units.md#result)
remain, with five through eight unit marks or one double and
four through six units. A [block of six marks](few-units.md#six-point-blocks-of-unit-centers)
at a unit center accounts for every other such center it contains
when at most ten points are marked and there is at most one double.
Run `python3 -B few_units.py`.
On thirteen points [fixing a matching before choosing the cycle](paired-cycles.md#theorem)
hides eighteen arbitrary five-sets, or fifteen and all extensions
of a triple. Thus [some mark still needs paying](paired-cycles.md#leaving-only-ordinary-demand)
after all classes above size 550 at fourteen are replaced by stars.
At least six smaller classes remain, or at least five if there is
a surplus center. Run `python3 -B paired_cycles.py`.
For a further restriction, the [378-member bound](wide-thirteen.md#theorem)
works directly on thirteen points even without completing a class.
At high diversity the [three possible centers](wide-thirteen.md#freedom-to-choose-a-triangle-center)
all have an opposite pair with at most one miss. Run
`python3 -B wide_thirteen.py`.
[There is no surplus](no-surplus.md#theorem) among classes of size
above 550. The [mixed matching table](no-surplus.md#mixed-prescriptions-on-twelve-points)
and [two smallest charges at a collision](no-surplus.md#five-or-six-small-classes)
leave 43 rows with $j=6,7,8$ small classes, and exactly $j-5$ mark
units left after replacing the large ones by stars. The exceptions
still count as losses. Run `python3 -B mixed_matchings.py` and
`leancap-run python3 -B no_surplus.py`.
[Thinning the matching pool](six-centers.md#arbitrary-sites-beside-four-or-five-quadruples)
allows eleven arbitrary sites with four prescribed quadruples, or
eight with five, on the same twelve points.
Of the remaining classes, [each of size at least 517](wide-fourteen.md#theorem)
is a triangle or has a triple in all but two exceptions. Down
to 503 members, the [gap in diversity](wide-fourteen.md#variance-and-shadows)
is 47 through 116. Run `leancap-run python3 -B wide_fourteen.py`.
[Assigning the medium classes](unit-fourteen.md#forcing-an-assignment)
eliminates all sixteen rows with a double mark. Only five through
eight single marks remain. Use the [two prescribed edges](unit-fourteen.md#two-medium-classes-at-full-points)
for two disjoint triangles. Run `python3 -B unit_fourteen.py`.
[The last 27 rows](fourteen.md#assignments-and-deletions) give
**all folds at fourteen**. With one unassigned mark keep the
two cheapest classes and use a [third frequent point](fourteen.md#two-more-trace-bounds)
in addition to a common pair. With three, first count on twelve
points to force Hall's condition, then on eleven points to
[avoid using three triangles](fourteen.md#three-unassigned-marks).
Run `python3 -B fourteen.py`. At fifteen retain
the mark demand on fourteen points together with losses from the
classes removed at a surplus center. [The restriction theorem](projection.md#theorem)
gives caps of 552 at fourteen and 410 at thirteen for classes
of size at most 726 at fifteen. Use the original maximal completion.
An exception using a deleted point would [force a quadruple](projection.md#an-exception-using-a-deleted-point)
up to one outlier. Run `python3 -B projection.py`.
[Weights four and five at fifteen](fifteen-weights.md#result) are
excluded, giving the test at **fold 16**. Run `python3 -B fifteen_weights.py`.
[With a triple mark](surplus-fifteen.md#result) only four through
seven further unit marks are possible. The [cost of deleting a
mark](surplus-fifteen.md#charging-a-deleted-set) includes its effect
on the exceptions at the surviving marked centers. [Three deletions](surplus-fifteen.md#three-deletions)
give matching contradictions. Run `leancap-run python3 -B surplus_fifteen.py`.
[Choosing the class on fourteen](middle-fifteen.md#the-two-deletions-at-fifteen)
excludes 41 of the 68 distributions. In particular a triple mark
requires at least five small classes. If a class lies in a triangle
apart from a few outliers, [randomize the choice of center](middle-fifteen.md#three-ways-of-making-a-matching)
before prescribing its opposite side. Run `leancap-run python3 -B middle_fifteen.py`.
For the other 27 distributions, [at size at least 672](wide-fifteen.md#theorem)
one can already use a triple and two outliers or a triangle at
fifteen. Such a class outside the triangle case has at most
55 exceptions, which helps count on the complement of all points
short of their assignments. Run `leancap-run python3 -B wide_fifteen.py`.
[No triple mark](triple-fifteen.md#result) now gives the sufficient
test at **fold 11, price 37**. If a single mark unit is unpaid,
try [assigning a medium class](triple-fifteen.md#schedules-with-at-most-one-surplus-point)
before deleting three points. With two surpluses, [force all
medium centers into the unpaid set](triple-fifteen.md#two-surplus-points).
Run `leancap-run python3 -B triple_fifteen.py` and
`leancap-run bash replay-ten-losses.sh`. The remaining weights
are units and doubles. [Eighty-five losses on eleven points](losses-eleven.md#theorem)
rule out a fourth surplus point. [Seven lists on twelve](low-fifteen.md#four-deletions-and-seven-lists)
rule out a third. Run `python3 -B losses_eleven.py` and
`leancap-run python3 -B low_fifteen.py`. [At most three doubles](low-fifteen.md#result)
remain. [One cycle for nine four-sets](doubles-fifteen.md#nine-four-sets-in-a-cycle)
and [removing a medium class](doubles-fifteen.md#removing-a-medium-class)
exclude all 33 distributions with at least two doubles. Run
`leancap-run python3 -B doubles_fifteen.py`. [Hiding 24 sites](cycle-cover.md#theorem)
on thirteen also works with four-sets at a cost of three each,
and then the allowance is 25. Run `leancap-run bash replay-cycle-cover.sh`.
[A triple and five lists](triple-lists.md#theorem) with two extra
sites cost at most nine on a matching. This handles a deletion of
three points of combined weight at most three, with two surplus
assignments and one medium class. Run `leancap-run bash replay-triple-lists.sh`.
[The last four-small-class cases](four-small.md#theorem) are now
excluded. Run `leancap-run python3 -B four_small.py`. With two
surplus points at least one mark unit is unpaid. The
[mixed matching bounds](mixed-lists.md#theorem) handle two
triples even with four lists through four-sets. [Charging all
the small classes](two-surpluses.md#result) leaves eight
distributions with two surplus points, both marked. All large
classes have marked centers and at least two exceptions. Run
`leancap-run bash replay-mixed-lists.sh` and
`leancap-run python3 -B two_surpluses.py`. The function
`survivors` returns all eight distributions with their possible
charge and loss totals. [Disjoint or identical triples](strict-lists.md#disjoint-or-identical-triples)
and [counting complementary pairs](strict-lists.md#four-triples-and-complementary-pairs)
exclude the last two distributions, with a surplus at the double.
Run `leancap-run bash replay-strict-lists.sh` and
`leancap-run python3 -B strict_surplus.py`. The
[size-375 threshold](size-375.md#theorem) forces any such
restriction to use [the sole unpaid point](unit-surpluses.md#a-single-unpaid-point)
in both remaining distributions with a double and the one with
six units. This leaves **exactly five unit marks** if there are
two surplus points. Run `leancap-run python3 -B size_375.py`
and `leancap-run python3 -B unit_surpluses.py`.
In the three remaining distributions the four lists at the
two surplus points [cannot all use common four-sets](four-cores-fifteen.md#theorem).
The [five-pair price](paired-thirteen.md#theorem) applies because
the two cores at one center are equal or disjoint and any core
with two marks has the same property across centers. Run
`leancap-run python3 -B paired_thirteen.py`.
The [size-369 bound](size-369.md#theorem) gives a pair with at
most one outlier, two four-sets or at most thirteen exceptions.
Run `leancap-run python3 -B size_369.py`. The [four-set exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
now applies to each list at a unit mark in this support.

[An unpaid mark](paid-fifteen.md#result) is now necessary also
with zero or one surplus point. This excludes 284 distributions.
[Seven pairs on fourteen](paired-fourteen.md#theorem) handle
the large lists left by the forest schedule. Run
`leancap-run bash replay-cycle-cover.sh 6` and
`leancap-run python3 -B paid_fifteen.py`. The larger budgets
`7` and `12` in that shell script give **23 at fourteen and
[26 at thirteen](cycle-cover.md#theorem)** for the number of
arbitrary sites hidden in one cycle. With one unpaid mark,
try assigning a small class there or deleting several small
classes at full centers.

[A double now requires exactly one surplus point](filled-double.md#result).
The [price of the three cheapest classes](filled-double.md#pricing-three-classes-with-full-choices)
uses the maximum price over possible centers of a triangle.
To bound a sum of small prices from above, cap the number of
occurrences of each price by a one-point deletion. Run
`leancap-run python3 -B filled_double.py`.

[Six small classes are excluded with a double](six-double.md#result)
using [the five-mark restriction](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
[Two triangles](six-double.md#two-triangles-and-two-designated-four-sets)
can pay two designated four-sets at the surplus point, even if
the triangles meet. Run `leancap-run python3 -B six_double.py`.
[Seven or eight small classes also exclude a double](unit-fifteen.md#the-last-distributions).
Of seven controlled classes one has only full choices and at least
one more has some full choice. This suffices even when both are
triangles since every common vertex is full. Run `leancap-run python3 -B unit_fifteen.py`.

[Exactly one surplus point is necessary](filled-units.md#result)
also with unit marks alone. [Two surpluses](last-triples.md#result)
fail by the four-set exclusion and two matching tests. To rule
out no surplus, use the [missing-column price](thin-three.md#theorem)
to control the Hilton–Milner classes, then the
[two-column test](two-hm.md#two-columns-with-a-name-lost-at-each-point)
and [moving the center](moving-hm.md#theorem) with six marks.
These last two tests hold at every order from fourteen, using
[paired columns](paired-columns.md#theorem) and
[the extra color with disjoint blocks](spare-column.md#theorem).
[Hall's condition](filled-units.md#halls-condition-at-nine-and-ten)
and a choice of assignment with acyclic opposite pairs finish
the larger numbers of small classes. Run
`leancap-run bash replay-last-triples.sh` and
`leancap-run python3 -B filled_units.py`.

With six small classes and one surplus, [the unpaid mark
cannot be offered](five-edges.md#one-unpaid-mark-at-fifteen)
by a class of size 672 through 726. On any ground [five given
edges of a linear forest](five-edges.md#theorem) leave room for
five arbitrary sites, and one pair plus five triples also works.
Run `leancap-run bash replay-five-edges.sh`.

[Six small classes](six-units.md#result) fail by joint deletion
prices using the individual marks. [Seven](two-unpaid.md#result)
fail by the [two-trace cycle bound](two-unpaid.md#a-cycle-hitting-two-short-traces).
With [eight or nine](unpaid-fifteen.md#theorem) there are three
or four unpaid marks. At most two fixed centers can coincide
at an unpaid point. A list without a common triple can be
[priced a second way](short-tails.md#theorem), which is decisive
when there are many prescriptions. At five marks with two
classes at each of two centers, [four common triples](unpaid-fifteen.md#four-fixed-classes)
can be hit together. Run `leancap-run python3 -B five.py` for
these checks and compare [five.txt](five.txt), with the separate
matching and cycle replays above.

For an independent check of seven and eight, including support
nine without its block bound, run `leancap-run python3 -B seven_units.py`.
[One forbidden triangle vertex](seven-units.md#one-forbidden-triangle-vertex)
gives only one possible obstruction to hitting three traces.
When both fixed triples contain the forbidden vertex, deleting
it can [absorb an extra class](seven-units.md#four-triangles-at-one-unpaid-point).

The [graph estimate](star-prices.md#independence-with-designated-stars)
retains the star sizes when deleting an ordinary vertex. The
[unit-layer bound](star-prices.md#saturated-sites-on-one-unit-layer)
counts the extensions of other ordinary pairs at saturated sites.
The [nesting lemma](laminar.md#a-nesting-lemma-at-any-one-point)
holds at a single point of choice by sorting exception counts before
enlargement. The [two further unit marks](laminar.md#two-further-unit-marks)
calculation keeps the groups of repeated neighbors together. Replay
`leancap-run python3 -B laminar.py`. At 22 try requiring a
simultaneous deletion whenever five pair stars at the heaviest
point can be joined by classes at all the remaining marks. The
pair prescriptions at the heaviest point reduce to a matching.

For a single transversal pair, [the sharp cross-intersection sum](cross-four.md#theorem)
lowers $T_1$ by $\binom{n-7}3-\binom{n-10}3-1$ when both
endpoints have at least three exceptions. The remaining case of
two exceptions at an endpoint allows a cheap deletion. These
statements concern maximal classes on the original ground.
Run `python3 -B cross_four.py`.

[One marked point of any weight](one-mark.md#theorem) costs
**$n-8+w$** at base one for every $n\ge10$.
The [six-point complement](six-outside.md#theorem) is excluded
by hand for every order. In a hypothetical first failure on $m$
ordinary points, some $m-5$ points see $m-9$ names and every one
of the $m-5$ points is essential. The [neighboring-window argument](six-outside.md#comparing-two-assignments)
uses two edges on the four outside points to keep each stable set
in one of the two windows. On the five-point complement
[some pair](five-outside.md#result) allows a missing name at every
inside point. The [two repeated blocks](five-outside.md#two-repeated-names-at-a-pair)
now [both have size five](nine-blocks.md#theorem). This gives
the [one-mark price at fifteen](nine-blocks.md#one-mark-at-fifteen).
[Comparing two assignments on a square](adjacent-pairs.md#a-square-with-four-outside-points)
forces the repeated names to agree for the nine-point case.
[Bad edges in two blocks](nine-blocks.md#which-pairs-of-a-block-can-lose-a-free-name)
then leave enough room for a final path prescription. [A cube of signs](active-cube.md#result)
excludes total sizes seven and eight by hand. The other assigned
names require their own point on the ground with this pair added,
and have no further common point even with just one outside point.
Take $L$ to consist of all names of $C$ except the two repeated
ones. For any five pairs on the inside points and the two added
points, [inactive edges](active-cube.md#paths-of-inactive-edges)
must connect opposite cube vertices when either orientation is
allowed. The case of two five-point blocks has four free names.
[Exchanging active four-sets](active-paths.md#two-points-make-the-disjointness-graph-bipartite)
gives a second test. Ordered pairs of disjoint active sets cannot
reach their reversal by exchanges witnessed locally by two points.
At nine block points [every three block points contain a witnessing
pair](active-paths.md#deleting-a-free-name-at-nine-block-points).
At ten, [two complete edges](paired-edges.md#cube-lemma) force
the same two repeats at every neighbor with at most one common
point. [Suitable paths](one-mark.md#edges-and-paths-on-one-block)
on the two blocks lose at most one endpoint in total. This gives
the same final contradiction as at nine. Run `python3 -B square_cube.py`
and `python3 -B block_paths.py`. For two marks and $m$ ordinary
points, use the theorem to find $m-4$ ordinary points seeing $m-8$
names. The double-marked complement caps the number of names on
every $m-3$ ordinary points at this same value in a saving.
[One weighted column](weighted-cube.md#theorem) preserves the
cube argument when ignoring one mark and keeping the full palettes
at the other. For each ordinary outside pair with exceptional
triples of empty intersection, the [two blocks](weighted-cube.md#consequence-for-two-marked-points)
again have total size at least nine.

[Two marked points are settled at every order](two-marks.md#theorem).
The [ordinary-pair theorem](ordinary-pairs.md#theorem) forces a
common point on every pair with exceptions. At nine block points
an [odd cycle](ordinary-pairs.md#the-odd-cycle-at-nine) replaces
the four-column comparison. In either block size a
[single additional edge](ordinary-pairs.md#using-all-four-outside-points)
suffices to finish. Four pairs with a unique common point form
a cycle. With two repeated names at each pair,
[pooling](optimal-traces.md#theorem) rules out even one more
outside point. With one repeat [all four edges agree](two-marks.md#one-repeat-on-every-edge)
on the five-point block and ultimately on the exceptional name.
Use the one-mark checks above and `python3 -B three_thirteen.py`.
For three marks, the [two-group lemma](optimal-traces.md#a-version-with-two-groups)
can force two disjoint traces simultaneously missing an entire
inside palette of minimum size.

[Three marks are settled at every order](three-marks.md#theorem).
When the $m$ ordinary points alone are considered, the first step
forces $m-3$ points seeing $m-7$ names for $m\ge11$. Use the [eleven-point theorem](chain-eleven.md#consequence-for-three-marks-at-fourteen)
at eleven. For $m\ge12$ use [alternating pairs](rainbow-pairs.md#consequence-for-three-marks).
Chen's ordinary alternative coloring lemma assumes global optimality.
[Local growth](palette-growth.md#theorem) and the
[signed-face calculation](rainbow-pairs.md#counting-interlacing-pairs)
only need a local palette bound and give a path keeping the same
colors all the way to the reversed pair. This also shortens the
one-mark proof since either side of a rainbow pair sees all $m-8$
names on its complement. Run `python3 -B palette_growth.py`.
The [one-symbol argument](three-marks.md#one-extra-symbol) handles
both palette sizes at once. The marked vectors orient pairs of
four-sets with the same $m-8$ names in their complements. Two
disjoint triples seeing the same $m-7$ names in their complements
cannot extend to such a pair. This rules out the last possible
obstruction to filling all dual cells.

With four marks [some $m-2$ ordinary points see $m-6$ names](four-signs.md#theorem)
in any saving, for every choice of ordinary colors. One marked
column [detects changes](four-signs.md#detecting-a-change) across
all four columns. At complementary pairs of marks compare the
six palettes on each triple. This makes the [two-pair test](four-signs.md#a-triple-and-a-pair)
consistent in either direction. At a pair whose complement sees
all $m-6$ names, every disjoint four-set with one mark has to
take at least one of those names.

[Restoring real colors](four-palettes.md#theorem) requires
**at least $m-5$ ordinary names** in a four-mark saving.
For $m\ge12$ this is exactly $m-5$, every point is common to
some ordinary class, and two distinct names must each have three
common points. For two disjoint pairs seeing the same $m-6$ names
on their complements, [a local comparison of chains](four-palettes.md#comparing-the-boundaries)
eliminates the possible obstruction. For a pair opposite a
singleton, [priority for a distinguished list](four-palettes.md#the-pair-opposite-a-singleton)
works for one such list at a time.

[Keeping the remaining boundaries](four-cores.md#theorem) gives
two disjoint groups even at ten or eleven ordinary points.
Each group loses the same one or two colors throughout. The pairs
losing just these colors form a graph containing a three-edge star
or a cycle. At [a pair opposite the empty set](four-cores.md#two-kinds-of-boundary-at-size-two)
the extra positive name allows a cone. Thus one cannot infer
that each pair occurs with an even number of singletons. On a
group of three points all three pairs must occur.

[Four marks are settled at every order](four-marks.md#theorem).
A first failure needs **at least five distinct residual marks**.
An odd contribution forces a second pair through the opposite
singleton. This is exactly the extra pair needed to
[block a triangle by a path](four-marks.md#a-triangle-and-a-further-pair).
The [order for the six palettes](four-marks.md#comparison-orders)
can depend on the common ordinary list of the two triples, since
all comparisons needing consistency keep one triple fixed.
[Replacing a sign by an ordinary name](four-marks.md#removing-the-signs-from-two-triples)
uses the common first-column list on the fixed opposite pair.
For five marks the full marked site leaves $m-5$ ordinary names
globally. [Start at this marked site](five-palettes.md#theorem)
and record the names outside its palette seen on adding a trace.
Where only one such name occurs, two disjoint active triples force
[just two tuples](five-palettes.md#only-two-tuples-in-the-presence-of-disjoint-triples)
for every other active triple. This works because a third triple
meets at least one of the first two in at most one point.
[The two possible configurations](five-palettes.md#coupling-to-the-ordinary-coloring)
also specify every name on the ordinary complements. The first
case has a four-set opposite a triple and a common list of two.
[Three disjoint triples](five-blocks.md#theorem), one with an
opposite four-set, force five star classes and three labels in
the ten marked-pair columns. [The common edge](five-bridges.md#theorem)
then fills the two-name boundary. In the remaining case, at any
active triple with an opposite active four-set the active triples
avoiding it are intersecting.
[No exchange can reverse two triples](turn-palettes.md#theorem)
for arbitrary weights. The [tree of lists](triple-lifts.md#theorem)
provides a choice in each column with several lists. Excluding
[two constant four-sets](turn-palettes.md#two-constant-four-sets-are-impossible)
lets these choices propagate through all incompatible columns.
The [count for a single tuple](five-majority.md#taking-a-majority)
then forces nine constant columns at turns, contradicting one
single-mark site. Thus the four-set in the two-name case must
[contain a triple missing a name](turn-palettes.md#consequence-for-the-two-name-alternative).
Moreover [the graph of four-sets](fourset-graph.md#theorem)
with intersection at most one as adjacency is bipartite on
the whole active family. Its odd cycles would have to be
triangles, which give the three disjoint triples already excluded.
[The parity test](two-name-parity.md#what-the-test-decides) now
allows arbitrary paths, with decisions fixed only through size five.
An odd subcollection must contain both [a deficient triple in
a four-set and a deficient pair in a triple](two-name-parity.md#a-pair-and-a-triple-must-both-be-deficient).
[The graph of one-name tuples](tuple-graph.md#theorem) is
bipartite even when triples meeting at one point are joined
if the two remaining pairs extend disjointly off that point
using one further name. [Descending to pairs](pair-parity.md#result)
uses these preferences to turn (4) into a symmetric weight on
interlacing deficient pairs. For this step give up the five
alternating points. The weight is the sum of a directed coefficient
with even degrees in both arguments and a correction determined
by the deficient lists. [Four-sets with disjoint partners](paired-foursets.md#theorem)
rule out four unions of disjoint pairs. When both orders have
directed coefficient one, the two pairs of extra points must
share one point. [The two pairs cannot exchange](symmetric-pairs.md#theorem)
through such states, ruling out an odd sum whenever the directed
coefficient is symmetric. The [four-set witness theorem](crossing-pairs.md#theorem)
settles asymmetric coefficients too unless there is an
[odd degree](pair-parity.md#when-a-degree-can-be-odd).
[Preferences chosen at pairs](pair-preferences.md#theorem)
remove this last difficulty. Count outside names only on sites
with at least two ordinary points. This prevents a triple
opposite a four-set with the same list from using an outside
name at every one of its ten marked pairs. On an intersecting
family the preference may depend on the opposite pair. To
coordinate these preferences, [shorten paths on tuples](tuple-graph.md#opposite-parts-differ-in-every-entry)
and check [paths through nine steps](pair-preferences.md#short-path-check)
by `python3 -B pair_paths.py`. The [case of disjoint triples](five-squares.md#checking-even-degrees)
uses the two original tuples.

Thus [all the squares fill](five-squares.md#theorem).
For arbitrary weights on five points a saving would force
a rainbow pair of ordinary four-sets with **all three remaining
names on both sides**, even with the restricted lists. The
five alternating points are no longer required. [Order the exceptions of the outside names](rainbow-exceptions.md#a-general-ordering-argument) by deleting a remaining set of indices if they all miss its complement. Each chosen exception uses at most three earlier points, giving at most sixteen outside points. [Keep one side, omit one mark](rainbow-exceptions.md#independent-points-and-the-equality-case) and charge the opposite site before applying the twelve-point matching theorem. This leaves at most fourteen outside points. [Four groups](rainbow-greedy.md#result) exclude equality, so the least failure on five marks has order at most 26. [Take the individual marks first](rainbow-greedy.md#the-forest-after-two-choices). The remaining forest forces the first two groups each to have three ordinary vertices, contradicting [ten greedy counts on eleven points](rainbow-greedy.md#eleven-vertices-with-two-predecessors). At thirteen outside points [every first singleton takes exactly three](rainbow-triples.md#result), using the actual predecessor lists. Take a four-set that can accept one mark. After deleting it [try a new order](rainbow-triples.md#reordering-after-deletion) on the remaining nine points. A nonempty set must withstand deleting points of degree plus cost at most two. The [singleton projections](rainbow-slots.md#four-groups-of-outside-points) would group the indices into four cliques. A group missed by every run must have just one point, and [a clause proof](rainbow-slots.md#a-singleton-group) excludes it. The remaining problem has an exception with an extra point on at least one side. Use the [two cycle tests](rainbow-slots.md#two-cycle-tests) for any choice of the witnesses. Even without a new order, [complementary pairs](rainbow-triples.md#complementary-marked-pairs) on the remaining four marks and the [eleven-point cycle](rainbow-triples.md#the-cycle-excluding-a-cheap-four) still give separate tests. The open
problem at general order is the two-sphere at size eight. In fact
[an odd number of rainbow pairs](sphere-parity.md#why-the-links-have-odd-total-degree)
have nonzero degree. Use each ordinary complement of size $p$
separately. Orient the corresponding rainbow pairs in any
way and [count extensions of ordered triples](sphere-parity.md#the-directed-coefficient).
If the resulting coefficient is symmetric, only interlacing
triples matter. [Four colors on the triples](sphere-colors.md#a-sufficient-condition-for-zero-parity)
would suffice if opposite sides have disjoint colors and at
most three occur opposite each pair. A single marked-pair
column gives the latter bound on taking first names. There
is [a separating column](sphere-colors.md#a-source-of-distinct-colors)
at each pair of four-sets, but it may vary. In the asymmetric
case [the additional terms](sphere-parity.md#a-cochain-on-the-octahedron)
involve triples each losing a name, possibly different names.

In the symmetric case, suppose a nonempty collection of
rainbow pairs for one list uses just eight ordinary points.
Any two disjoint triples have only two possible completions
on those points. Thus whenever a pair occurs so does the
pair after exchanging any two points across the split. This
forces all 35 complementary pairs. All sites meeting both
the five marks and these eight points then use only $W+4$
names, since their ordinary trace lies in a four-set of the
collection. The [mixed-site theorem](mixed-thirteen.md#theorem)
excludes this with arbitrary weights on all five marks, omitting
the pure sites on both sides. Thus a symmetric obstruction must
use more than eight ordinary points.
The [local alternative](mixed-two.md#a-restricted-local-alternative)
uses only sites with one or two points in a specified triple.
It is checked by `leancap-run python3 -B mixed_two.py`.

The first open order is sixteen. [All supports at twelve](twelve.md#theorem)
are settled. For total mass at least four the diversity budget forces
enough near-stars to apply one of two deletion bounds. For smaller
mass use [three marked points](trace-bound.md#exact-price-for-three-marked-points).
A separate [cube proof](matching-cube.md#theorem) handles all weights
at once even after forbidding a matching. Try keeping disjoint pairs
of leaves from several deletions. Each pair accounts for an entire
block of exceptions, regardless of its cardinality. With arbitrary
weights [every matching retains at least ten losses](ten-losses.md#theorem)
in a saving. This is sharp on the matching and gives **at least
42** overall. When deleting classes with a common pair or triple,
[prescribe an internal edge](ten-losses.md#ignoring-a-pair-or-triple)
to retain the bounds 27 or 34 off its extensions. The proof uses
[exact nonlinear coefficients](ten-losses.md#matching-the-nonlinear-part)
and [optimal net weights in each direction](ten-losses.md#paying-the-directions).
Run `leancap-run bash replay-ten-losses.sh`. For a shorter proof
of the earlier [six-loss bound](six-losses.md#theorem), the [exceptional sign
profiles](five-losses.md#two-finite-sign-inequalities) can be
tested by normalizing just one parity half. Run
`leancap-run bash replay-five-losses.sh`. For the sixth loss,
[sum changes by direction](six-losses.md#summing-changes-by-direction)
and retain their residues modulo sixteen to eliminate the unbounded
number of signed coordinates. Run `leancap-run bash replay-six-losses.sh`. With three
ordinary colors at twelve the [hexagon calculation](hexagon.md#theorem)
allows nine more losses on the matching or 41 arbitrary losses.
Run `python3 -B hexagon.py`.
For losses through fixed four-sets, [charge whole squares](square-cover.md#theorem).
Each four-set costs just two sites on the matching and four in the
whole-ground bound. Run `leancap-run bash replay-square-cover.sh`.
The [coupled choices](square-cover.md#choosing-whole-squares)
matter because a local half-square fixes its other endpoint.

At thirteen the shortfall budget from stars is 693. The
[large-class reduction](large-thirteen.md#result) and
[three-mark theorem](three-thirteen.md#theorem) leave only
$(W,z)=(4,4),(5,4),(5,5),(6,6),(7,6),(7,7)$. Between five and
seven classes have size at most 405. Every other class has a
marked center and all their centers together fit under the weights.
[Ordered repair](repair.md#ordered-repair) forces a one-exception
class to have six marked points, and a group with a common
quadruple can leave losses only at sufficiently heavy extensions.
The [collision theorem](thirteen.md#theorem) closes all six cases.
Its [degree bounds](thirteen.md#excluding-high-diversity) and
[split shadows](thirteen.md#forcing-two-or-three-frequent-points)
identify enough additional centers that some point $v$ receives
$e_v+1$ classes. A matching hides all but three of their exceptions.

At fourteen [one marked point](one-fourteen.md#theorem) is settled
at every weight. Every disjointness coloring of the five-sets of
thirteen points has nine points seeing at least five names. The
[incident-square theorem](square-cube.md#theorem) supplies an
eight-set seeing four. [Merging names](seven-fourteen.md#a-test-by-merging-names)
on stable sets forces disjoint exceptions in every cyclic order.
[Missing names](one-fourteen.md#missing-names-on-eight-windows)
then reduce the cases by symmetry.
Run `python3 -B square_cube.py`, `python3 -B seven_fourteen.py` and
`python3 -B one_fourteen.py` in that order.

[Two marked points at fourteen](two-fourteen.md#theorem) are settled
at all weights. Keep four names seen on at most eight ordinary
points and a fifth outside them. On every eight ordinary points
the union of the marked palettes for one mark and the ordinary
names exceeds any one marked palette by at most three names.
The [four cases](two-fourteen.md#four-cases) use the positions of
the marked points on a cycle to produce windows missing one of
the four names. Run `python3 -B two_fourteen.py`.

[Three marked points at fourteen](three-fourteen.md#theorem)
also cost exactly $6+W$ at all weights. In a saving the
[component theorem](chain-eleven.md#theorem) and
[seven-point bound](seven-traces.md#theorem) force the first
appearance of four names at **exactly eight** ordinary points in
every choice of ordinary names. Run `python3 -B chain_eleven.py` and
`leancap-run bash replay-seven-traces.sh`. Two disjoint sites
missing the four names must leave out a marked point. Both can
use a single mark. On seven points [put all four outside ordinary
points consecutively](seven-traces.md#the-six-pairs-of-outside-ordinary-points)
to prescribe any split and any one avoided point on one side.
On eight, [ordinary exchanges](seven-traces.md#exchanges-from-eight-points)
give a degree bound on the complementary triples. A pair of degree
at least three forces every other pair in each of its triples to
have degree one. The [outside-pair words](eight-traces.md#a-word-on-seven-positions)
give five cases. Either all ordinary outside pairs have full
words, of types 53 and 44, or some pair of an outside ordinary
point and a mark has seven named positions of type 511, 52 or 43.
Run `leancap-run python3 -B six_triples.py`. The exclusion of a
[third name with two repeats](eight-traces.md#a-forbidden-pattern-for-any-support)
works even with arbitrary marks off the chosen eight.
[Five propagation proofs](three-fourteen.md#replay) exclude all
these cases. Run `leancap-run python3 -B three_fourteen.py`.
The four-mark theorem lowers the sufficient fold at this order to 21.

With **four** marked points at fourteen a saving forces a
[rainbow Johnson triangle](four-columns.md#finding-an-odd-cut-of-swaps)
among any choices on the ten ordinary points. This holds at
arbitrary weights. More generally for any two names, join
adjacent five-sets if either of the two complementary six-sets
at the exchange misses one of the names. Some component must
contain complementary sites. The [four weighted columns](four-columns.md#theorem)
require at most $W+3$ names outside the prescribed list.
[Disjoint columns in a row](four-columns.md#at-most-two-names-on-a-three-dimensional-face)
bound the new entries in every other row of a face. This works
even when two disjoint pairs of columns give two different
repetitions. A [partition of the four columns](four-columns.md#no-exchange-in-a-square)
prevents a swap for any choice of the repeated name.
[One fixed matching](four-matching.md#theorem) suffices when
both names survive each pair deletion. On its cube there is a
path to the opposite transversal using only edges with at least
one inactive trace among the two opposite edges. A third name
can occur in a three-dimensional face, but [moving first at a
double repetition](four-matching.md#paths-with-a-prescribed-first-step)
cancels the extra step. The [general four-mark proof](four-marks.md#theorem)
handles the rainbow case as well.

For larger supports the twelve-point matching theorem still applies
after deleting two points if the two deletions together release
two names beyond the marks there. For the earlier four-mark reduction, delete
two ordinary points and pair the other eight ordinary points.
It suffices for the ordinary complements of the sixteen full
transversals to see two fixed names. Pair the marks among
themselves. Every retained site avoids both names since its
ordinary trace lies in a full transversal. It also suffices for just one transversal
to miss one of the two names, with the other name present there.
There are then at most four losses after dropping the names, one
per mark at that single transversal. Each triple of choices extends
to two different transversals.

Replay `python3 -B trace_bound.py`, `python3 -B local_thirteen.py` and `python3 -B three_thirteen.py`, then compare `five.py` with
[five.txt](five.txt). Keep the support and mass of each exclusion
alongside any change in the maximum sufficient fold.

## What is the mathematical object?

In the Kneser graph $KG(n,k)$ the vertices are the $k$-subsets of $[n]$ and edges mean disjointness. One color is an intersecting family. A multicoloring buys a multiset of these families, and pays one per family. Vertex $S$ needs a specified number of memberships. For fold $kq-r$, with $0\le r<k$, Stahl predicts a cost of $qn-2r$.

The [larger program](../cost.tex) asks how graph structure controls the costs of prescribed local behavior. Here the graph is fixed and highly symmetric. The freedom lies in the required memberships. A point mark at $i$ adds one demand to **every** set through $i$. An incidence loss subtracts one at **one** set, with demands clipped at zero. The disparity in scale between these two operations is central.

Write $e(S)=\sum_{i\in S}e_i$ and $W=\sum_i e_i$. At the normalized fold $d=k-r$, a full star at $i$ pays for a mark exactly. A palette saving one color would have
$$b=n-2r-1+W,\qquad D(S)=d+e(S).$$
The higher folds are included by adding $q-1$ to every point weight. If $c(S)$ counts the palette's memberships, its exact repair cost is
$$\sum_S (D(S)-c(S))_+.$$
Minimizing this over palettes gives the distance to saving one name. Zero is a counterexample to the predicted price. At rank four the sharp universal tolerance is 26.

This formulation explains why marks keep returning. Stripping full stars from a hypothetical uniform counterexample creates a nonuniform demand. Deleting a nearly full star can simplify that demand at the price of a few exceptional sets. **A theorem about robustness supplies the induction hypothesis that an exact-price theorem needs.**

## State of the results

| Question | What the current proof gives | Scope |
|---|---|---|
| [Rank four](distance.md#theorem) | Price $qn-2r+W$ survives 26 arbitrary losses | All $n\ge8$, folds and nonnegative integer marks. Computer-assisted |
| [Rank five](five.md#theorems) | Price $qn-6+W$ at fold $5q-3$, and the corresponding formulas for residues 0, 1, 2 | All $n\ge10$ and all marks. Residue 4 remains open |
| [Four marks](four-marks.md#theorem) | Price $n-8+W$ for demand $1+e(S)$ | All $n\ge10$ at rank five, arbitrary mass on up to four points |
| [Rank-five loss at twelve](ten-losses.md#theorem) | **Ten** on each perfect matching, [at least 44 overall](Matching-44.md#theorem) | Any $W+3$ intersecting families, demand $1+e(S)$ with arbitrary marks |
| [Two flips](paired-steps.md#theorem) and [random faces](face-centering.md#theorem) | At $2k+2$ points, $d+e(S)$ costs $2d+2+W$ for arbitrary marks | $1\le d\le k$, either $k\le4d+1$ or $2d+1\ge11(k+1)^{2/3}$ |
| [Two weighted pairs](two-weighted-pairs.md#theorem) | At $2k+2$ points, demand $d+e(S)$ costs $2d+2+W$ for marks on at most four points | Every $k\ge2$, $1\le d\le k$, arbitrary mass on that support |
| [Unrestricted rank-four distance](distance.md#theorem) | **35 at eight, 30 at nine, 27 thereafter** | Fold $4q-3$, arbitrary weights. Gives leading coefficient 27 at residue three in every higher rank |
| [Sharp restricted distance](triangle-radius.md) | Exactly 27 from order ten onward | Unmarked. Every class either has a point missing at most three members, or lies in a triple-majority class |
| [All ranks](robustness.md) | Finite eventual polynomial description of the distance. [Leading coefficient](radius-core.md) reduces to rank $r+1$ | The smaller-trace constraints in the marked problem are essential to the lifting argument |

**Read the rank-five frontier as a first-failure statement.** If residue four fails, the least failing order is between 16 and 25. The last line of [five.txt](five.txt) gives one sufficient $Q$ per order. At that order test the uniform price $Qn-8$ at fold $5Q-4$. A saving at a smaller $q$ propagates to $Q$ by adding natural layers. The separate [unit test](Lower-Units.md#theorem) gives price 24 at fold 6 on sixteen points. The others run from price 43 at 17 to price 67 at 25, all at fold 11. These are sufficient tests jointly. Eliminating 26–42 as *first* failures does not establish unconditional prices there while smaller orders remain open.

## What actually changed the proofs

### A failed global count can still tell us what to delete

Summing demands and using a bound on each class charges a membership at an already full vertex just as much as a membership at a short vertex. This is the main weakness of pure capacity arguments. But near the capacity limit many classes must have a particular structure. That information can be worth more than the numerical bound.

At rank five, double demand, the decisive step was to distinguish Hilton–Milner classes from two kinds of classes with four transversal pairs. A transversal pair meets every member. In a maximal family it forces every extension of the pair. Count how many classes of each kind must be present, then choose **a subcollection** to remove. A center used twice, a center at a mark and a center outside the marks have different effects. Keep their signed surpluses until after the removals.

In [batch deletion](five.md#batch-deletion), ten points carry 126 complementary pairs. Fewer than 126 local losses leave an intact pair, which bounds the sum of the ten smallest surpluses. Together with the total sum this forces at least eleven nonpositive entries. These yield a smaller marked problem. Removing all available classes can overspend the loss allowance. The quantifiers matter here. For every possible profile there must exist a choice of removals for which **every** resulting child is impossible.

### The location of an exception matters more than its count

One hundred missing sets through the same pair can disappear from a stable Kneser graph by making that pair consecutive. A handful of unrelated holes may require genuine work. This is why the recursion tracks pairs, triples, quadruples and isolated losses separately. The [five-loss cycle lemma](four.md#five-arbitrary-four-sets-after-three-short-prescriptions) extends any three-edge linear forest to hit five more four-sets. Its finite part enumerates how the remaining sets can meet the forest, independently of the ambient order.

The [winding argument](winding.md) illustrates a different way to escape enumeration. Without a rainbow Johnson triangle, the color map lifts to a tree. Two disjoint sets moving through exchanges cannot swap their lifted positions consistently with zero winding on elementary loops. The useful invariant is the behavior of two moving sets. A table of allowed colors on one fixed neighborhood obscured it.

### Preserve the information that the extremal comparison wants to throw away

The transversal pairs form a graph. Independent sets in that graph have to be covered by the exceptional parts of classes. An affine lower bound on their number per edge can be proved by cloning to clique unions. The unconstrained comparison forgets that a few centers already cover every edge. [Pinned pricing](radius-core.md#retaining-an-independent-set-in-the-price-calculation) preserves the resulting independent subset while cloning outside it. It brought order 19 down to nine profiles and later closed several smaller marked cases in the five-loss theorem.

[Endpoint deletion](endpoints.md) finished those nine by using the same degree twice. High degree limits the support of the independent members in a unique-pair class. Low degree leaves many independent triples that extend through the endpoint. Either extreme costs something. This is a reusable tactic whenever two relaxations prefer incompatible extremizers.

At rank five the corresponding incompatibility is visible at marked sets. A pair joining a mark to an unmarked neighbor forces many incidences, some beyond demand. [Simultaneous crossing prices](five.md#several-simultaneous-unit-marks) charge excess on sets containing exactly one mark, correct for multiple pairs belonging to one class, and allow for losses from stripping marked centers. The one-mark result alone still left both orders open. Several distinct unit marks have the same maximum weight as a single unit mark and therefore the same fold parameter.

## An alternative at high orders

At the high end [the order-40 argument](forty.md#result) separates one double mark from unit marks. For units, count the second incidence even on a four-set with one unmarked edge. Use the common-neighbor inequality before cloning the zero group, then take the best affine bound for each resulting partition. [At 39](thirtynine.md#result) the [pair approximation lemma](pair-approximation.md#lemma) handles the largest classes with zero or one transversal pair by paying for all pairs from one point to one exceptional member. [At 38](thirtyeight.md#result) both ends of a single pair can supply further pairs. A repeated ordinary edge has its price shared between the marks. [At 37](thirtyseven.md#result) a repeated four-point trace reduces the price of a concentrated class, and one pair can pay for all losses in a deletion at a double mark. [At 36](thirtysix.md#result) the ordinary graph pays for independent sets and [low degrees](thirtysix.md#the-two-layers) in a single cloning calculation. This excludes the last eleven profiles. Run `leancap-run python3 -B thirtysix.py`.

[At 35](thirtyfive.md#result) choose one copy per distinct exception of the ordinary Hilton–Milner classes. For any odd subset of the marks at most four of these exceptions meet it in a majority. [A split exception](thirtyfive.md#four-leaf-classes-with-six-marks) forces two replacements at each unit mark, restricting four-leaf stars there. [At a common center](thirtyfive.md#identical-singleton-groups) retain the coinciding singleton groups in the balancing argument. Run `leancap-run python3 -B thirtyfive.py`.

[At 34](thirtyfour.md#result) every ordinary edge has just one color, and every triangle uses at most two colors. An ordinary edge closing a wedge in a Hilton–Milner class can [close at most four such wedges](thirtyfour.md#which-colors-can-close-a-triangle), at most one if it belongs to a four-leaf star. To use the triangle count, [price edges and triangles on each nonneighborhood](thirtyfour.md#a-recursion-on-nonneighbors) and recurse from independent five-sets to independent triples. Run `leancap-run python3 -B thirtyfour.py`.

[At 33](thirtythree.md#result) charge additional memberships outside the forced pairs. An ordinary independent four-set with only one crossing edge at a unit mark still needs a second payment there. [Pay for high degrees](thirtythree.md#an-edge-price-paid-out-of-high-degrees) when pricing the four-sets, using the same ordinary graph as for the independent five-sets. Run `leancap-run python3 -B thirtythree.py`.

[Retain the ordinary points together with the marked leaves](retained-five.md#theorem) to cap the unforced ordinary part by $T_t(m+k)-L_{m+k}(t)$ when a pair star at an ordinary center has $t$ leaves, $k$ marked. The proof covers arbitrary restrictions on at least twelve points, including those that become stars.

[At 32](thirtytwo.md#result) keep the ordinary restriction in three ways. Bound the unforced members as above, [hide traces from a common cycle](thirtytwo.md#hiding-classes-on-a-cycle) and [price points, pairs and exceptions together](thirtytwo.md#pricing-deletion-of-ordinary-points). Run `leancap-run python3 -B thirtytwo.py`. At 31 the same bounds leave gaps even for five unit marks. [Grouping the outside points](rainbow-greedy.md#result) separately excludes support five at 27 through 31. A useful next step is to count what the classes with many ordinary transversal edges can pay at a mark when the ordinary degrees are known. For the graph calculation include the class whose **only** transversal pair joins two marks. Counting single edges only at ordinary centers fails already at seven marks on 36 points.

[Through two units](pair-overlap.md#repeated-hits-and-triangles) retain the excess on triples with repeated hits and the triangles on unhit points. The [discount table](pair-overlap.md#several-hits-of-one-color) compensates for counting several edges of the same color. Its sum is determined by class types even before placing them. [Repeated marked centers](marked-copies.md#blocks-and-multiplicities) use at most three classes at one center. Two centers carrying three each cannot share a unit leaf. Run `leancap-run python3 -B check_pair_overlap.py`.

[Coloring the edges of an induced graph](colored-edges.md#a-price-per-edge-and-per-color) gives a stronger estimate on one unit layer. On the unhit points each class contributes a star or a triangle, with a known maximum number of four-sets it can pay. The price per available color accounts for several edges that give only one payment. At 24 ordinary points, nine crossing incidences and eleven available colors this raises the lower bound for $F_y+40D^+$ from 1138 to 1362. [Delete all edges](colored-edges.md#a-single-marked-point) belonging to colors with a group at this mark before counting the available colors. Run `leancap-run python3 -B check_colored_edges.py`.

[Two ordinary leaves](ordinary-paths.md#two-paths) require a path through their center on the cycle. At six marks and five or more such classes two paths fit. [Separate the four-leaf classes](ordinary-paths.md#four-leaves-at-a-mark) before using the trace table. The case with no quadruple traces can still have a class at a mark with four ordinary leaves if every exception also uses a mark. [A choice of saving](ordinary-paths.md#a-choice-at-six-marks) excludes four marked leaves in the six-mark case without a marked Hilton–Milner center.

[Two unit marks](paired-marks.md#result) can have at most three common transversal colors. Work on ordinary triples after setting those colors aside. Discard the ordinary edges in colors with a crossing group at **either** mark. Keeping them in the waste estimate would count payments twice. [The deficit and excess prices](paired-marks.md#linking-the-two-marks-to-their-individual-layers) use the same degrees as the single-mark calculation. Run `leancap-run python3 -B check_paired_marks.py` to compare with direct enumeration on 129,024 small cases and 864 larger grouped samples.

[At 31](thirtyone.md#result) the [212 rows](thirtyone.txt) cover 19 profiles. Run `leancap-run python3 -B thirtyone.py`. At 30 the same calculation left gaps with six units. [The bound of two centers](unit-columns.md#six-marks) applies even when the traces agree. In [the split case](thirty.md#six-unit-marks) use both ordinary centers to exclude any mixed marked star or triangle forcing a pair inside the split exception.

[At 30](thirty.md#result) the [698 rows](thirty.txt) cover 20 profiles. Run `leancap-run python3 -B thirty.py`. [Price the pairs in that subset](thirty.md#pairs-inside-a-subset) separately and use the two shared singleton groups on every such pair. With a double mark, [charge its forced memberships](thirty.md#the-single-marks) even though the rebate for excess over two applies only at the other marks. Omitting this step left a gap at seven marks and 60 ordinary edges.

[Erasing down to five marks](rainbow-erasure.md#result) can leave arbitrary losses on sites with four of those marks. Preserve all memberships used on sites with at most two retained marks in their original colors. The rainbow construction applies with 22 originally ordinary points. When ordering the indexed colors, delete sets of **original** ordinary points only, inside the original saving. This removes $M_{43}$ at a unit among six marks from order 28. In the split case it also [raises the minimum number of exceptions](rainbow-erasure.md#a-split-exception) for $M_{33}$ inside the split site. The proof does need the full site of five marks and the sites with three marks and an ordinary pair.

[At 29](twentynine.md#result) the [1,042 rows](twentynine.txt) cover 15 profiles. Run `leancap-run python3 -B twentynine.py`. For a color with three or more exceptions [retain the sharper allowance](cross-mixed.md#retaining-the-exception-bound) even when restriction deletes those exceptions. Extend every projected trace on just one side of the cross-intersection condition. Extending both sides can lose cross-intersection. Use [every choice of cheap colors](deletion-prices.md#proof) for the loss tests at ten, eleven and twelve, taking care to count marked centers by weight. With six units the last uncovered range in the earlier cycle test had 31–33 ordinary edges, no degree above six and no split pure exception. [Separating the triple and quadruple counts](twentynine.md#refining-the-ordinary-trace-cases) closes that range.

[At six marks from order 28](rainbow-columns.md#result) no unit can have four ordinary leaves, even if all exceptions have an extra mark. After erasing it there can be several short sites at the same four-set. Keep the common name in all of them. If the four-set meets the indices being deleted, every added site and every loss disappears. If it misses those indices, use the [original classes](rainbow-columns.md#ordering-after-the-transfers). The previous argument requiring only original ordinary memberships can fail precisely at a transfer onto an ordinary site.

[With a split and six units](split-traces.md#six-units-at-order-28), only the omitted mark can now center four-leaf classes at 28. Two distinct splits exclude every one. At a unit inside a pure exception, mixed traces with two or three ordinary leaves are [unique up to repetition](split-traces.md#counting-distinct-traces). A repetition has the same three ordinary leaves, so its two crossing groups coincide.

Before the shared-cost argument, at 28 the order-29 prices left gaps already with six or seven unit marks. In particular the seven-unit calculation can use several copies at a marked Hilton–Milner center at the same time as two pure exceptions having second copies. Track the position of these copies in the six-point block and which crossing groups they permit. A failed price gives no coloring.

## Verification and publication boundary

The arguments here combine written combinatorics, external extremal theorems and exact Python and C++ checks. [Batch.lean](Batch.lean) verifies the surplus and trimming implication from two numerical hypotheses for every rank. It does not prove the complementary-pair premise, the extremal estimates, the finite recursions or the coloring theorems end to end. SAT-free means that these proofs do not depend on the older Boolean refutations. It does not imply that the calculations are formalized. The [earlier audit](../stahl-four/README.md) has a separate scope.

From this directory with the repository toolchain on PATH, replay the following. Keep Python assertions enabled. The two comparisons should be silent on success.

```bash
set -eo pipefail
leancap-run python3 four.py | diff - four.txt
leancap-run python3 five.py | diff - five.txt
for script in neighborhoods.py check_radius.py radius_core.py pinned.py endpoints.py neighborhood_price.py triangle_radius.py
do
  leancap-run python3 "$script"
done
lean Batch.lean
```

The nine lines from `pinned.py` are intermediate survivors. The nine positive margins from `endpoints.py` eliminate them. The order-19 column in `radius_core.py` is likewise an intermediate bound. Keep those stages distinct when reporting a replay.

For a publication pass I would first separate the proof of each structural lemma from its numerical interface. Audit the allowed equality cases in the cross-intersection bounds, the direction of rounding in every price bound, and the distinction between a repeated membership and two different colors. A particularly useful independent check would reconstruct the list of residual states before each elimination. Comparing only the final maximum fold can miss a skipped support. The [research index](README.md) should stay the entry point for current proofs as the frontier moves.
