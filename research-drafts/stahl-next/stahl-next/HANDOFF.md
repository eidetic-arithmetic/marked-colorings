# How much does one fewer color cost?

## Twenty-three five-coordinate patterns

[Fold the five-cube at opposition](Five-Axes.md#a-graph-on-sixteen-vertices)
and the cutoff of twenty leaves exactly 12,150 orbits with
five essential coordinates. The [extension tests](Five-Axes.md#extension-tests)
leave 892 after packing and **23** after 848 integer price tables.
The [replay](Five-Axes.md#replay) on base `f43c56d7b` matched
the full [remaining list](five_remaining.txt) byte for byte.
All eight orbits with an empty palette are excluded. Apply
odd-walk separation and conditioning to the 23 remaining
strings. The general bound stays at 79.

## Seventy-nine misses for ordinary coverage

The [complete charge-18 replay](Eighteen-On-Cube.md#replay)
gives **at least 79 misses** for three intersecting families
of five-sets on twelve points. The [cutoff and empty palettes](Eighteen-On-Cube.md#reduction)
and [outside tests](Eighteen-On-Cube.md#excluding-every-extension)
cover 410,920,755 assignments. Against `c0b66e5c4` there
were zero two-empty assignments and **zero unresolved cases**.
The [90 construction](Odd-Split.md#a-sharp-loss-on-a-single-layer)
leaves eleven between the bounds. Reuse the same list through
budget 81 by the [nineteen-retained exclusion](Simultaneous-Pairings.md#a-cutoff-at-eighteen),
strengthening the tests outside the cube. The marked problem
still has a separate lower bound.

## Fifty-four with marks and ninety through four coordinates

For arbitrary nonnegative integral point weights on twelve
points, **at least 54 incidences are missing** against demand
$1+e(S)$ with $W+3$ intersecting families. The [twelve-loss
test at total 53](Twelve-At-53.md#the-two-restrictions)
is complete. Both [sign replays](Twelve-At-53.md#replay)
for `7a4df4c06` passed, with 210 and 1,399 lists within the
omission bound and zero survivors. For a further increase,
test the switch budget $3W(F)+S(F)+6E\le108$ and strengthen
the low-count comparisons at total 54.

For ordinary three-colorings, [at most four essential coordinates
at any one minimizing matching](Four-Walks.md#the-theorem)
now imply **at least 90 misses**. [Conditioning on a site of
orbit size one](Four-Walks.md#conditioning-on-a-site-fixed-by-the-averaging-group)
resolves the last string. Against `24cb01175` the
[combined replay](four_walks.py) covered all 45 classes and
the older two scripts reproduced their counts. The
[three-majority example](Four-Walks.md#why-the-known-example-needs-six-coordinates)
needs six coordinates at every minimizing matching. Continue
with five coordinates, then the full six.

## Recovering a whole matching from conditional counts

The first two conditional means [recover the count on every
matching](Thirteen-Cover.md#reconstruction-on-twelve-points)
for arbitrary real weights on five-sets of twelve points.
The two marginal tables left at size 56 would each give
[an impossible count of $38/3$](Thirteen-Cover.md#the-alternating-cycles).
Thus **$N(13+16t)\ge57+66t$** for $t\ge0$, even with signed
integer multiplicities. On the base `7a4df4c06` the
[checker](matching49.cpp) with `-DCOVER_13` passed with
undefined-behavior checks, giving 1,240 lists, 110 tables and
two survivors before reconstruction. The three older modes
reproduced their counts. Seek a cover of size 57 or test the
divisibility of every reconstructed count before completing
the next marginal table.

## Two low comparisons and a shared incoming occurrence

Whenever some matching retains at most eleven marked deficits,
[at least 54 are necessary](Two-Returns.md#at-least-54-if-a-matching-retains-at-most-eleven).
The hypothesis is just the layer property at counts up to eleven.
A [bonus at ten](Two-Returns.md#a-bonus-at-ten) and two
[simultaneous low translates](Two-Returns.md#why-two-low-translates-must-coexist)
give the improvement. On the base `c0b66e5c4` all
[88 integer price rows](two_returns.py) passed.

In every twelvefold cover of size 53, some [tight matching has
at most nine occurrences per omission](Nine-Omissions.md#a-nine-omission-bound-at-53).
Each required incoming occurrence at an ordinary switch [also
enters at a central switch](Nine-Omissions.md#two-uses-of-an-incoming-occurrence).
For marked deficits this leaves the [twelve-loss sign test at
53](Twelve-At-53.md#the-two-restrictions). The slack replay found
210 lists within nine and none with signed price at most 84.
The [equality replay](Twelve-At-53.md#replay) now also passes.
Both parameter settings of the shared source were compared with
their separate replays and all four modes compiled.

## Forty of forty-five four-coordinate patterns

With fewer than 90 misses a minimum matching using exactly
four essential coordinates must have one of the [five listed
strings](Four-Axes.md#the-remaining-patterns). The [checker](four_axes.py)
at `5a4afe9c0` counted 2, 14 and 29 classes with 12, 16 and 20
forced misses and verified [40 certificates](four_axes.txt).
The [five remaining patterns](Four-Walks.md#the-theorem) are
now excluded by odd walks and a split at one site.

## Averaged prices for changing palette restrictions

For a minimizing matching of a proper partial three-coloring,
[one four-coordinate pattern of charge twelve](Cube-Prices.md#a-bound-from-four-coordinates)
forces at least **84** misses overall. Averaging the inequalities
[before imposing restrictions](Cube-Prices.md#averaging-before-using-the-restrictions)
allows the same prices for arbitrary changes of the pattern.
[Partitioning on the first missed witness](Cube-Prices.md#a-partition-of-missed-witnesses)
also avoids repeated branches. Against `b16f5d982` the small
[integer replay](Cube-Prices.md#checks) returned 167336.
The 1,200,001-assignment test through number 80,000,000
resolved every case. The full `-DPROVE_79` replay restarted
with both improvements. Require zero unresolved cases and
check all completion counts before raising the unrestricted 75.

## Marked deficits exceed the matching minimum

With arbitrary nonnegative integral weights totaling $W$ on
twelve points and $W+3$ intersecting families of five-sets,
[at least 53 incidences are missing](Twelve-Deficits.md#at-least-53-deficits)
against demand $1+e(S)$. The [52-site example](Cycle-Cover.md#construction)
attains the exact twelvefold matching minimum. It cannot be the
deficit list of such families. The [split at equality](Twelve-Deficits.md#splitting-at-equality-in-the-sign-budget)
forces the payments on one side and allows
[exact costs and gaps](Twelve-Deficits.md#enumerating-exact-totals)
on both. Both [full replays](Twelve-Deficits.md#replay) at
`deadf4741` passed. Of 33,888 equality orbits, 3,931 payment
lists reached the last test and none had at most eight losses
per omission. No list reached that test in 12,400 slack orbits.
For 54, use the forced layers at ten and eleven twice and
revisit the omission and signed bounds at twelve with $3W(F)+S(F)\le84$.

## Ninety-one when three coordinates are essential

At a minimum matching an enlarged complementary palette using
[exactly three essential coordinates](Three-Axes.md#a-minimum-cube-using-three-coordinates)
forces **91 misses**. Using at most three forces 90. The
[odd closed walk inequality](Three-Axes.md#a-certificate-for-fixed-palettes-in-any-number-of-directions)
combines with matching comparisons to give an integer certificate
in any dimension, preserving extra misses throughout. The
[checker](axis_walks.py) at `f4816166e` reproduced bounds
$3696/41$ and $90122/1000$ for the two new patterns. The next
test is the 45 patterns using four coordinates, including the
two that force just twelve misses on the original matching.

## Twenty-eight marks and seven disjoint partners

Every matching in an odd disjoint graph in the four-face
kernel [retains at least 28 vertices](Curl-Pressure.md#result),
so the graph has **at least 118 vertices**. The proof uses
[19 directional profiles](Curl-Pressure.md#light-projections-and-directional-profiles)
and [four distance cases](two_center_price.py), with 1,459,864
RUP inferences in the latter at `5004f0e8c`.
[Unrestricted winding deletion](Winding-Deletion.md#the-bound-on-the-remaining-misses)
now permits 28 extra sites.

If each six-set has a colored facet and every active miss has
a private face, [at least 86 misses are necessary](Winding-Rows.md#what-any-further-cube-bound-would-give).
The sharp **90** holds when [each inactive miss sees all three
colors on disjoint sites and at most seven disjoint misses](Winding-Rows.md#seven-disjoint-partners).
The [replay](winding_rows.cpp) gave 19,115,884 positive-cost
assignments. Next seek 30 cube marks, which would remove every
condition on the inactive rows. Separately work out which
active rows can replace a private component.

## Winding repairs on a single matching

[Repairing the retained tests alone](Matching-Winding.md#repair-at-an-omitted-pair)
gives a [weighted bound](Matching-Winding.md#the-weighted-bound)
against `6a2da550a`. In particular **90 misses are necessary**
if each six-set has a colored site, active misses have private
faces, and each inactive miss has at most five disjoint partners
or a point in all its disjoint partners. There is no limit on
the number of winding failures. Next bound the repair sums over
all inactive rows and analyze the active components lacking
private faces.

## A single flag and no other marks on its axis force 32

[Classifying adjacencies by the curl or a second witness](Sharp-Pair.md#adjacencies-in-a-projected-cube)
forces [32 marks](Sharp-Pair.md#reaching-thirty-two) if some
direction has a single flag and no other marks. The
[replay](slab_stability.py) checked 44 cases at `6a2da550a`.
Also every live direction at price twelve and sixteen marks
in the light five-cube [has at least four marks](Flag-Equality.md#four-marks-on-each-live-axis),
with all six [width cases](flag_width.py) checked. Next test
27 marks by projecting on the directions with most extra marks.

## Twenty-seven marks and 115 vertices

Equality at price twelve in the five-cube forces [even flag
counts and no extra marks on flagged axes](Flag-Equality.md#theorem).
The [checker](flag_equality.py) replayed all 80 cases against
`8b14e4428` with 1,627,789 RUP inferences. [Transferring the
parities to both slabs](Curl-Parity.md#the-surviving-directional-counts)
rules out 26 marks in six dimensions. Thus a disjoint odd kernel
graph needs [115 sites](Curl-Parity.md#result). At most 25 additional
sites now suffice for [the winding test](Winding-Deletion.md#the-bound-on-the-remaining-misses).
Next control the set of colored sites needed simultaneously
by failures at different misses.

In even dimension $n\ge6$, a direction with just one flag and
no other marks gives [at least $2b_{n-1}+3-n$ marks](Paired-Slabs.md#localizing-the-cost-of-a-conflicting-assignment).
In dimension six [stability at 16 and 17](Paired-Slabs.md#stability-in-dimension-five)
raises this to **31**. The [two replays](checkerboard_tight.py)
checked 24 and 20 cases on the same base. Look next for a price
penalty in each slab for the first few unflagged marks on a flagged axis.

## Discounting forced pairs gives 26 marks and 110 vertices

On the five-cube, [marks less opposite-pair flags cost at
least twelve](Flag-Price.md#the-five-dimensional-price) unless
some direction has at least seven flags. This absorbs the
repair on both projections and yields [at least 26 marks](Flag-Price.md#applying-the-prices-in-all-six-directions)
in dimension six. At `3fe96d55f` all 67 [price cases](flag_price.py)
passed with 683,956 checked inferences. Also in any even
dimension [a singleton direction costs an extra mark](Checkerboard-Slabs.md#the-bound)
above twice the previous minimum. The odd graph therefore
needs **110 vertices**, allowing twenty extra colored sites
in the [winding test](Winding-Deletion.md#the-bound-on-the-remaining-misses).
Next look for structural equality in the price bound and for
a common deletion set under that new allowance.

## Twenty-four marks and a hundred vertices

Every matching needs [at least 24 marks](Curl-Tight.md#result)
for an odd disjoint graph in the four-face matrix kernel.
The last unit follows by [forcing all the boundary edges at
the ends of a path](Curl-Tight.md#the-sparse-direction-without-an-opposite-pair)
and [switching at the third mark](Curl-Tight.md#the-sparse-direction-with-an-opposite-pair).
The [period divisor](Matching-Periods.md#recovering-the-middle-layer-by-disjoint-switches)
then forces **100 distinct vertices**. At `8431ed696` the
two extremal lists each permitted a cheaper [switch after
projection](Curl-Tight.md#switching-after-projection), in both
slabs at an endpoint or in one slab at the isolated center.
The [winding test](Winding-Deletion.md#the-bound-on-the-remaining-misses)
now allows ten discarded colored sites. Next classify the
five-dimensional equality cases with several flagged directions
and test whether 24 can persist.

## Restricting to one component

[Remove any closed family of private transitions](Winding-Deletion.md#the-bound-on-the-remaining-misses)
before testing winding. Either an odd private component
already gives 90 or **one component on four-face cycles**
after the permitted erasures needs at least 98 sites. The
[incidence version](Winding-Deletion.md#the-incidence-test)
allows blank six-sets. On a matching cube [compressing the
components](Component-Folding.md#a-dimension-reduction)
gives the sharp bound for arbitrary unions of interacting
blocks of size at most four. Checked against `0964fb535`.
Next bound the size of the smallest common erasure set
meeting the remaining odd walks.

## A signed progression and 98 vertices

For every integer $t$, retention of $7+16t$ on every matching
requires [at least $32+66t$ total weight](Seven-Cover.md#the-result)
even for signed integer site weights. The [eight-point
contradiction](Seven-Cover.md#twenty-eight-is-not-a-multiple-of-six)
also replaces the degree-zero computation for other odd
demands. At `deb9ba18d` the list check left exactly $1^3 3^9$
and $2^9 4^3$ and the independent table enumeration left
no table. At $t=1$ this raises the odd graph bound to **98**.
The [colored-site test](Curl-Projection.md#what-the-graph-bound-gives-for-partial-colorings)
can therefore afford up to eight additional sites. Next
resolve the signed total 32 and push up the 23 cube bound.

## At least 95 vertices without any replacement condition

An odd graph of disjoint five-sets with $PRP^{\mathsf T}=0$
over $\mathbb F_2$ needs [at least 95 vertices](Curl-Projection.md#the-unconditional-graph-bound).
In the [projection](Curl-Projection.md#the-repair-table-in-every-dimension)
all horizontal square tests are inherited. Repairing opposite
edges only at a direction with at most three marks proves
$b_6\ge23$ from the dimension-five replay, with **no
six-dimensional computation**. Checked against `989ddf814`,
including both choices of the vertical bits. This supersedes
the remaining singleton cases below.

For [partial three-colorings](Curl-Projection.md#what-the-graph-bound-gives-for-partial-colorings)
the first colored incidence test alone now suffices. Even
discarding up to five additional colored sites would give
90. Next bound how many sites must be discarded to deal with
simultaneous winding obstructions and seek $b_6=32$.

## No triangles or four-cycles suffice

[Sharpness for interaction graphs of girth at least five](Short-Interactions.md#the-theorem)
in every dimension uses the [odd sum around a five-cycle](Short-Interactions.md#the-five-cycle-and-its-parity).
At `a51e48510` the 32-case check gave four surviving families,
all with a nonsingular four-variable restriction. The [ordinary
square sum](Matching-Squares.md#curl-and-removing-a-flag) also
gives a bipartite matching interpretation for each axis.
[Six-dimensional replays](Matching-Squares.md#replay) passed
cases 0 and 18–33. Cases 1–17 require at most one opposite
pair per axis. Next exclude them after minimizing the flags
and try to prove the full bound for graphs with four-cycles.

## Sharp matching bounds through dimension five and on forests

[The least number of marked edges](Matching-Squares.md#sharp-through-dimension-five)
is $2^{n-1}$ through dimension five. In every dimension the
same bound holds when the [interaction graph has girth at least
eight](Sparse-Interactions.md#the-theorem), in particular for
forests. [The two-slab argument](Two-Slabs.md#assigning-centers-to-opposite-slabs)
uses the five-dimensional result twice, allocating different
centers to opposite projections. Against `f9de72267` the
[standalone checker](square_rup.cpp) accepted 463,469 inferences
for all 21 five-dimensional cases and 64,164 inferences for
the first six-dimensional case. Next finish the [six-dimensional
replay](Matching-Squares.md#replay) without restricting opposite
pairs and remove the girth hypothesis.

## What an odd graph forces on every matching

The [exact square projection](Matching-Squares.md#an-exact-projection)
reduces the odd interlacing class to antipodal edge pairs and
opposite squares, without any condition on replacements. Each
[corner and order](Matching-Squares.md#an-odd-sum-for-every-corner-and-order)
has an odd sum. When one axis meets every interacting pair,
[at least $2^{n-1}$ cube edges](Axis-Star.md#the-cube-theorem)
are marked, sharply, by [an antipodal boundary plus a
matching](Axis-Star.md#edge-boundary-plus-one-matching).
Checked at `0266f41f8` including the off-center triangle
identity. Next prove 22 marks for arbitrary six-dimensional
data and separately test when the colored incidences can be
chosen simultaneously.

## Two switch classes and one common colored site

In every rank [simplex switches](Interlace-Switches.md#all-ranks-and-all-allowed-pairs)
give exactly two classes of graphs in the face-matrix kernel,
distinguished by interlacing. The [formula on middle layers](Interlace-Switches.md#a-formula-in-complementary-middle-layers)
and its dual give simultaneous tests on arbitrary allowed edges.
Under six-set coverage, active privacy and at most five disjoint
partners per inactive miss, [one defective opposite site](One-Defect.md#the-theorem)
can carry all failing two-star configurations while retaining the
sharp lower bound of 90. The [check](one_defect.py) at `2f2225dfb`
reproduced all costs, including the cap 603 against a required 652.5.
Next project the middle-layer formula to matching transversals
and test every possible order of the matched pairs.

## Winding without local graph restrictions

With odd interlacing in every order, the face matrix identity
and simultaneous replacement at each ordered edge,
[exact path multiplicities](Unrestricted-Rows.md#multiplicities-one-through-three)
force **91 vertices** even with arbitrary neighborhood graphs.
Thus under six-set coverage and active privacy the sharp 90
follows from [two tests](Unrestricted-Rows.md#a-test-on-labeled-pairs)
on each inactive miss. Through five disjoint partners, only
[two opposite stars](Opposite-Stars.md#the-only-shape-at-the-threshold)
can obstruct them. The [integer replay](unrestricted_rows.py)
at `248387607` gave 610 feasible types among 1044 and maximum
1890. Seek to charge failed replacements to the other end of
the edge and handle the single colored site forced by the stars.

## Ninety from two matching coordinates

If some minimum matching admits complementary palettes depending
on at most two coordinates, [three matching averages and one
integer constraint](Two-Axes.md#the-last-two-units) give **90**
misses. In fact [sixteen prescribed misses and two groups of
one-color restrictions](Two-Axes.md#a-ninety-bound-from-sixteen-prescribed-misses)
suffice. They permit any number of extra misses. At `ef7bbd69f`
the [table check](two_axes.py) gave all 26 types. The
[winding calculation](cone_spectrum.py) also replayed with explicit
pair ordering. The first search exception at target 82 was exactly
this two-coordinate case. Next handle the remaining three-coordinate
patterns, especially the one with forced losses in two directions.

## At most eight losses per omission on one tight matching

Every twelvefold cover of size 52 has a [tight matching with
at most eight occurrences per omission](Eight-Omissions.md#the-conclusion).
Minimize the maximum omission over tight matchings. Projecting
the other occurrences with one [uniformly filled sign](Eight-Omissions.md#removing-repetitions-on-the-main-list)
removes repetitions at a most frequent omission if that maximum
is at least eight. At ten a [second switch](Eight-Omissions.md#the-finite-list-and-the-second-switch)
excludes all 3,080 remaining lists. At eight one needs
$3W+S=36$ and at most three different omissions.
The [integer check](eight_omissions.cpp) passed on the revision
based on `cf8b6af35`. To get 53 for marked deficits, test
these restrictions on the allowed losses of the positive-cost
signs. The unrestricted three-family computation through charge
18 continues, with a slow group near assignment 78,900,000.

## Refreshing directions chosen from the whole input

A [short pilot message](Pilot-Selectors.md#the-gain-on-the-unclean-count)
reduces the remaining mean weight of unclean incidences per block
to $O(\sqrt n\,k^{-5/3}\log n)$ for bounded $s$. The message may
depend on the entire input. [Resample inside its cells](Adaptive-Refreshment.md#why-the-advice-costs-at-most-twice-its-entropy)
to keep the uniform law, paying at most twice its entropy and
[a square-root correction to the motion](Adaptive-Refreshment.md#paying-for-the-motion-chosen-after-inspection).
On the base `9353b5afe` this lowers the
[sufficient conditional coding exponent](Adaptive-Refreshment.md#how-much-accuracy-would-suffice)
to any fixed $\alpha>3/7$. Next establish a code **on the
selected cells**, or avoid conditioning by retaining the cost
of changes of the message in the flow.

## A code from rare patterns and short flows

[Sample a list of bits](Sampled-Entropy.md#a-coding-estimate-with-unclean-steps)
and integrate the edge flows on their image graph. An
[endpoint form of the small-set inequality](Sampled-Entropy.md#a-small-set-estimate-with-endpoint-charges)
and [the mass needed to escape a rare neighborhood](Sampled-Entropy.md#rare-patterns-force-mass-on-rare-edges)
give entropy $O((1+(pA+p^2B)^{2/3})\log(2N+2d))$ in the notation
there. At `6a2da550a` the resulting mean error for $A=O(\sqrt d)$
and $B=O(M\sqrt d)$ saves a one-third power of $M/\sqrt d$.
The direct block argument would need more than one half or a
better way of selecting the unclean directions.

## Selecting directions before transmitting palette values

[Refresh one block at a time](Block-Refreshment.md#one-pass-through-the-blocks)
by first resampling directions selected from the exterior bits,
then resampling the remaining bits conditional on a short message.
The final mutual information costs only the messages. At
`6e0dd672d` the [selection estimate](Block-Refreshment.md#selecting-the-unclean-directions-before-coding)
reduces the expected sum of unclean lengths by a factor $\sqrt k$
for $k$ blocks at $Q=O(\sqrt n)$. With bounded $s$, the
[conditional coding target](Block-Refreshment.md#the-target-coding-estimate)
would yield $\Delta<4n^{0.499}$. The tree argument gives
[the clean case](Block-Refreshment.md#the-case-of-a-clean-cube).
Extending the coding bound with error linear in the remaining
unclean length is open.

## Simultaneous expansion on the corrected palette

At the scales in [the expansion theorem](Palette-Expansion.md#expansion-away-from-antipodes)
one symmetric measure of bounded density works for every set
separated from its negative, including in the intrinsic metric.
The proof at `8b14e4428` charges [the mean number of active tests](Palette-Expansion.md#paying-only-for-the-mean-number-of-active-tests)
and uses [a fractional cover](Palette-Expansion.md#a-fractional-cover-and-its-dual).
Next seek an upper bound on the expansion that follows from the
low number of independent changes on a clean square.

## A linear waist for many tests

For $K$ simultaneous odd Lipschitz readings of the corrected
palette, [randomizing the largest reading](Many-Tests.md#a-logarithmic-dependence-on-the-number-of-tests)
puts a fraction $\gtrsim r/\sqrt n$ below $r$ on all readings
once $r\gg n^{3/8}\log(2K)$ with bounded $s$ and $Q=O(\sqrt n)$,
up to $\sqrt n$. The [short-flow bound](Palette-Flows.md#intrinsic-paths)
also controls the intrinsic distance using only local
identifications. Checked the two-gap estimate and the flow
norm at `0964fb535`. Next obtain a sufficiently small cover
of the corrected values or a substitute for it.

## A planar test on the corrected palette

[The two-dimensional waist](Palette-Waist.md#the-estimate)
at `f9de72267` bounds the lower tail for any odd 1-Lipschitz
map of the corrected palette to the plane. With bounded $s$,
$O(\sqrt n)$ errors and a map retaining a fixed fraction of
the minimum separation it gives $\Delta=O(n^{3/8})$.
Constructing such a map, or proving enough of the conclusion
for several maps collectively, remains open.

## Just two labels at each charged endpoint

[The endpoint comparison](Frequent-Corners.md#the-endpoint-comparison)
leaves a source supported on **at most two labels per corner**.
Each occurs on at least three eighths of the inactive saturated
directions there. The [integrated error and gradient
estimate](Frequent-Corners.md#the-potential-and-its-gradient)
at cutoff $T$ are $O(\sqrt{1+Q+T})$ in mean sum norm and
$O(1+Q+T)$ in mean squared gradient error. Checked the transfer
at `0266f41f8`. Next control the spread of the two labels under
integration.

## A pointwise square-root estimate for active changes

[Score both ends](Square-Fitting.md#the-score-of-an-incident-edge)
of each saturated active edge using all incident active changes,
then [assign one unpaid label](Square-Fitting.md#choosing-the-charges)
on each edge. On every fixed matching cube and every corner the
sum of square roots of the assigned multiplicities is at most
six times the square root of the number of active changes outside
their respective designations. Thus the [integrated active
residual](Square-Fitting.md#integrated-derivative) costs at most
$12\pi\sqrt Q$, giving $O(n^{1/4})$ at $Q=O(\sqrt n)$.
Seek comparable global control on the inactive saturated edges.

## Moving lists by stable degree trimming

[Stable graph trimming](Stable-Trimming.md#fractional-weights)
charges the weighted mass of changed edges and keeps all edges
with two low-degree ends. Apply it to each label's changes along
active cube edges. The [endpoint test](Trimmed-Fitting.md#a-bound-using-both-endpoint-multiplicities)
now allows different low-multiplicity lists from corner to corner.
For $Q=O(\sqrt n)$ designation errors in mean, the
[active residual potential](Trimmed-Fitting.md#a-smaller-contribution-to-the-residual-potential)
costs $O(n^{3/8}\log^{3/4}(2n))$ in the first moment.
The remaining challenge is the contribution from inactive directions.

## Simultaneous switches and sparse changes

[Uniform mixed corners](Uniform-Corners.md#a-coupling-criterion-with-no-inspection-order)
suffice for a path bound with an entropy cost for choosing an
empty pair. [Adaptive coordinate blocks](Block-Paths.md#a-matching-inequality-for-the-conditional-means)
retain the square-root estimate and detect aligned changes via a
partial matching of conditional means. For tests allowed to depend
cyclically on other signs, [thin the selected directions](Active-Paths.md#a-bound-with-interactions-between-tests)
and measure how often switching one changes another test. For
a fixed sublist with multiplicity at most $T$ at each corner
this gives [mean surplus count](Active-Fitting.md#result)
$O(\sqrt{T(1+Q)}\log(2n))$, with $Q$ the mean number of
designation errors. Next allow the sublist to change between
corners. On base `2503cdba4` the independent review also checked
the mixed-corner and block arguments. The [unmarked replay](Seventeen-On-Cube.md#theorem)
through charge 17 matched all 85,014,496 starting checks and
every depth count.

## Removing one pair at unchanged excess

[Uniform deletion](Weighted-Deletion.md#one-rank-reduction) takes
an opposite binary list of weight $N>2s+1$ on the middle layer of
$2n$ points to one of weight $N-2s$ on the layer of $2n-2$ points,
preserving edge cost at most $2s+1$. The input needs the square
median bound, automatic at integral weights. [Complete folding](Complete-Fold.md#priority-and-the-transverse-cost)
and [virtual median comparisons](Median-Folds.md#arbitrary-tests-in-the-transverse-graph)
supply the proof. [Fractional stars](Weighted-Deletion.md#failure-of-iteration-for-fractional-stars)
show precisely why these hypotheses cannot give induction.
The [nonuniform counterexample](Fold-Obstruction.md#data-and-calculation)
was also replayed at `dfbb525df` on all 90 edges and 90 squares.
Seek information specific to integral inputs that survives deletion.

For many pairs, [joint clocks](Joint-Folds.md#comparison-parameters-on-one-probability-space)
give agreement on comparison fibers across completions.
[Reversible folding](Reversible-Folds.md#a-single-pair) and
[translation](All-Reversible.md#translate-and-undo-the-translation)
preserve the uniform law and all averaged directional bounds.
[Predictable paths](Predictable-Paths.md#the-adaptive-path-theorem)
cost at most $\pi\sqrt{\mathbb E|I|}+2\Pr(I\ne\varnothing)$
above the even baseline for switches selected before inspecting
each current bit, in any adaptive order.

## Ninety misses using local witnesses and winding

For a partial proper three-coloring on twelve points assume each
six-set has a colored facet and each miss with a rainbow triangle
opposite it has a private four-face. Then [90 misses are necessary
and attainable](Local-Cone-Points.md#the-result) if, at each
remaining miss independently, its disjoint partners have a common
point or number at most four. The three local witness conditions
there suffice more generally. This removes the old cycle restrictions.
[Winding](Interlace-Winding.md#a-local-inequality-for-every-rank)
turns odd interlacing in every order into a local inequality in every
rank. [Counting paths with one exchange](Cone-Spectrum.md#paths-with-one-exchange)
and bounding the number of endpoint pairs by the Johnson spectrum
force 91 vertices in the residual graph. Both [winding](interlace_winding.py)
and [path](cone_spectrum.py) checks passed at `ca6d5b182` with
maximum differences 580, 630 and 632 for the three bipartitions.
[Cycle branching](Cycle-Branching.md#a-sharp-inequality-in-every-rank)
also gives a sharp excess bound over any field. Next handle disconnected
witness sets and determine how active misses without private faces
enter the same count.

## A tight matching that has to use several omissions

In **every** twelvefold cover of size 52, some [tight matching
uses several omissions and contains no layer](Mixed-Omissions.md#the-restriction-at-52).
The [extra charge for a switch](Mixed-Omissions.md#when-a-switch-must-cost-extra)
and [Fourier inversion modulo reversal](Mixed-Omissions.md#ruling-out-a-single-omission-everywhere)
give the stronger test (1) there. In particular a layer forces
a tight neighbor with at most eight occurrences per omission.
At `4c197dfdc` the [cycle check](cycle_cover.py) gave 6,840 tight
matchings with two in each direction and 1,980 with four in
each of three directions. To force 53 in the marked problem,
exclude (1) for actual color deficits. At equality in the cube
budget, every opposite edge pair with $T_iH=0$ must have
constant change count in its direction and zero losses.
The charge-18 run for unrestricted unmarked misses is pending.

## The exact twelvefold minimum and its whole progression

For arbitrary multisets of five-sets on twelve points the
[minimum at demand $12+16t$](Cycle-Cover.md#the-exact-progression)
is **$52+66t$** for every integer $t\ge0$, even with signed
multiplicities. The [cycles of a five-clique](Cycle-Cover.md#construction)
and two spare points give 52 distinct sites at twelve.
[Averaging signs](Cycle-Cover.md#a-sign-calculation) shows that
the only extra contribution occurs when a four-edge star
is paired internally. At `b3ffa119a` the [independent check](cycle_cover.py)
verified all sixteen parity classes on all 10,395 matchings.
Seek other exact progressions by prescribing the parity
vector. The next marked question is whether a twelve-loss
cube from the construction can arise from intersecting
families. Counting retained losses alone cannot give 53.

## Exact matching periods in every rank

For $k$-sets on $2k+2$ points the [least eventual period of
the matching excess](Matching-Periods.md#the-theorem) is $2^{k-1}$
unless $k+2$ is a power of two, when it doubles.
[Disjoint two-pair switches](Matching-Periods.md#recovering-the-middle-layer-by-disjoint-switches)
recover the even part of **any** real middle-layer function
from its transversal sums. A [signed majority on $2a-1$ points](Matching-Periods.md#a-signed-majority-at-every-other-size)
gives the converse with $a$ the two-part of $k+2$.
Arithmetic checked through rank 256 on the work based on
`025bb8792`. For nonnegative weights, classify the intersecting
families packing every balanced partition exactly once.

The nine- and ten-loss replays with the shared code from
`762f91152` reproduced 606,828,866 and 747,216,503 search
nodes respectively, with all 282 collections reduced at ten.
The compact rerun through eleven is still in progress.

## Two ways to keep the antipodal structure

An odd interlacing graph on $k$-sets, supported on disjoint
pairs and satisfying $PRP^\top=0$ over $\mathbb F_2$, has
[rank at least $2k$](Symplectic-Interlacing.md#the-result-in-every-rank).
At least $k$ independent cycles are necessary in one block of
the face incidence matrix. With the [cone and active privacy
hypotheses](Cone-Squares.md#the-bounds), this proves 90 whenever
each four-set extends to at most two inactive misses.
Try using the simultaneous exchanges of cone points on the
whole cycle.

[Common clocks](Clock-Folds.md#construction-and-proof) improve
the fractional folds. They preserve opposition in every sample
while reducing expected Hamming distance to one on each cube
edge, also controlling the transverse edges of a
[partial matching times a Johnson layer](Clock-Folds.md#the-antipodal-matching-application).
An [endpoint loss](Clock-Folds.md#a-version-with-an-endpoint-loss)
is transported by a second chain. One still needs compatibility
across different matchings. Checked both arguments at the
working revision based on `309625b95`.

## Matching covers, disjoint misses and moving allowances

At the [cutoff of eighteen through total 81](Witt-Period.md#excluding-nineteen-on-every-matching)
the independent enumeration from `e871df13a` also gives 342
degree lists and zero tables. A [Witt design and a signed
covering argument](Witt-Period.md#the-exact-density-obstruction)
give least eventual period sixteen and transfer five bounds to
entire progressions. Find the remaining signed optima and use the
new cap in the unrestricted three-family extension problem.

If every six-set contains a colored site and active misses have
private faces, a counterexample below 90 with cone points at
the inactive misses forces a [parity graph with a four-face
identity](Cone-Squares.md#the-bounds). In particular
[three disjoint partners per inactive miss suffice for 90](Cone-Squares.md#three-disjoint-partners-cannot-suffice).
How large must the cycle space supporting the graph be?

For arbitrary rank [fractional folding](Fractional-Folds.md#the-contraction)
removes moving allowances on a cube by solving a linear system
or [one direction at a time](Fractional-Folds.md#one-direction-at-a-time).
The result is an antipodal real map with unit edge bound.
The remaining problem is retaining separation on enough faces
with one choice of owners.

## A matching retaining at most eighteen

[At size at most 81](Simultaneous-Pairings.md#a-cutoff-at-eighteen)
any multiset has a matching retaining at most 18. The case
of degree zero in the [eight-point check](Eight-Remainder.md#the-eight-point-check)
transfers from eleven to nineteen, raising the two-edge lower
bound to 169. All three modes of [the checker](matching49.cpp)
passed with undefined-behavior checks on the revision based
on `3982730eb`. Try using this bound for a target of 82.

## Reordering the outside packing at charge 18

The first run of the [charge-18 checker](cube_extension.cpp)
at `3982730eb` stopped on assignment 54,258,179. Its 17 known
misses and disjoint pieces accounted for 78, with no usable
branch. Exchanging the two ends of coordinate four (numbered
from zero) gives a different packing that closes that case
after 18 child checks. The [retry rule](Simultaneous-Pairings.md#changing-the-order-of-the-packing)
uses the same inequalities, carrying along every previous
witness deletion. The restarted full run is pending. Check
the unresolved count at the end before raising 75.

The separate [sharp four-color calculation](Triple-Pricing.md#replay)
was replayed at `3982730eb`. It reproduced the 329,436
triple tests, 40 surviving triples and 681 final calls.

## Choosing the matching by two counts

In any rank a single system of complementary palettes gives a
[sharp joint average](Palette-Averages.md#a-joint-bound-in-all-ranks)
for the number of forced misses minus a charge for empty
vertices. On twelve points a putative total of at most 76
allows a [minimum matching with at most 17 forced misses](Palette-Averages.md#the-consequence-at-twelve-points)
unless it has an empty palette. At most eighteen actual misses
are needed in either case. Now account for the missing
one-color witnesses through that budget. The clean
[triple pricing replay](Triple-Pricing.md#replay) of `8384febea`
also matched all counts through the 681 final calls.

At arbitrary biases the [signed sum on a random path](Residual-Bridges.md#coupling-two-samples)
has mean exactly the residual potential. The positive shortfall
from the predicted separation has a [moment bound](Residual-Bridges.md#a-tail-bound-with-prescribed-pairs)
when the orientations of the biases are random. Checked the
independent clocks and conditional opposite samples at `0f1751193`.
For deterministic orientations a covariance with the unpaid
increments is still uncontrolled.

## No twenty-one on a minimum matching below ninety

Every multiset of at most 89 five-sets on twelve points
has a matching retaining [at most 20](Simultaneous-Pairings.md#a-cutoff-at-twenty).
At any minimizing matching, [two opposite choices of three
simultaneous switches](Simultaneous-Pairings.md#proof-by-two-opposite-choices)
bound the missing count on that cube and the number of
outside losses containing exactly one full pair. This works
with just a sublist of known misses. The
[two-edge checker](matching49.cpp) passed both modes under
undefined-behavior checks against `727f40f11`.
The default [cube replay](cube_extension.cpp) still targets
75. Compile with `-DPROVE_79` to use the [new inequalities](Simultaneous-Pairings.md#combining-with-forced-outside-losses)
at charge 18. The full run for 79 is pending. Check the
branch assertions and sums of the completion counts.

## Sharp 90 for every proper four-coloring

In **every** proper four-coloring of the five-sets on twelve
points, [each color occurs at least 90 times](Triple-Pricing.md#the-sharp-bound-for-intersecting-misses).
Equivalently the exact unmarked minimum with intersecting misses
is 90, with no condition on six-sets. This settles the last
case in [the least profile argument](Minimum-Profile.md#the-results).
At a $3311$ member, [testing every two rows](Triple-Pricing.md#a-table-on-pairs-of-words)
leaves masks for the possible scarce colors. The [triple
test](Triple-Pricing.md#testing-triples-and-finishing) leaves just
40 triples requiring a fourth row out of 329,436. The calculation
using `f3d1f8f44` finished in 681 final calls. The upper bound uses
strict majorities on blocks of sizes 5, 3 and 3.

A smaller unmarked example would have two disjoint misses.
The general bounds are [75](Seventeen-On-Cube.md#theorem)
without marks and [53](Twelve-Deficits.md#at-least-53-deficits) with them.
Next use the constraints at both ends of a disjoint pair or
show that some optimal deletion set is independent.

## An elevenfold cover without a layer hypothesis

For an arbitrary multiset of five-sets meeting every perfect
matching in at least eleven transversals, the [abstract minimum
is at least 49](Eight-Remainder.md#the-elevenfold-covering-theorem).
The [eight-point calculation](Eight-Remainder.md#the-eight-point-check)
and [compatibility across all first edges on ten points](Eight-Remainder.md#compatibility-on-ten-points)
give an obstruction modulo 23. Both checkers passed with
undefined-behavior checks at `75bb95f39`. The [stronger
marked bound of 53](Twelve-Deficits.md#at-least-53-deficits) uses the
structure of the colors. The [cycle cover](Cycle-Cover.md#construction) now
attains 52 at twelvefold coverage.

## Two obstructions allowing disjoint misses

For any pair $p,q$, count four-sets $S$ outside the pair with
$S+p$ or $S+q$ missing. Counts zero through five force
[at least 100, 98, 96, 93, 91 and 90 misses](Protected-Pair.md#statement).
The zero case is sharp. The argument lifts hexagon labels
through [damaged Johnson cliques](Protected-Pair.md#an-integer-on-the-johnson-graph)
and uses a [boundary estimate for 2-intersecting families](Protected-Pair.md#a-boundary-estimate-on-ten-points).

For **every** order, pair consecutive points. The order ideal
generated by the retained misses has [size at least 90](Shifted-Cube.md#a-sharp-bound-for-every-order),
also sharp. In particular shifted misses cannot beat 90.
[A cut on parallel cube edges](Shifted-Cube.md#a-cut-for-parallel-missing-edges)
works in all dimensions. Replayed 3,555 patterns and 596 ideals
at `07a299673`. The outstanding problem is to exploit the many
orders simultaneously or change the coloring to reduce its
ideal without adding misses.

## What fails away from face centers

With $s=k-1$ and excess one, [paired comparisons and tags](Biased-Faces.md#programming-the-constant-part-of-the-list)
attain the full biased loss of the mean palette on a $k$-face
for every law with individual switching probabilities at most
$1/4$. Thus the [center estimate](Residual-Faces.md#two-bounds-for-product-means)
cannot be extended by improving this prediction estimate alone.
Use the cancellation with the paid part of the potential.

## At least 52 losses with arbitrary point weights

On twelve points with demand $1+e(S)$ and $W+3$ intersecting
families, [every matching retaining at most eleven losses
contains the whole ten-site layer](Eleven-Deficits.md#the-bounds).
Thus [two changes of reference](Layer-Return.md#using-the-change-twice)
give 53 when such a matching exists. Otherwise the
[twelvefold cover](Matching-52.md#an-abstract-covering-theorem)
gives **52**. The [calculation](Eleven-Deficits.md#replay)
against `4280fd023` finished all 12,400 orbits and 3,375
reductions without a counterexample. An extra loss permits a
nonoptimal payment. The [adjustment](Eleven-Deficits.md#why-the-relaxation-preserves-a-whole-layer)
only removes losses. Compare the compact replay with this count
and test the next obstruction at twelve retained occurrences.

## The antipodal potential on faces

The [face estimates](Residual-Faces.md#two-bounds-for-product-means)
give $\|\widehat u\|_1\ge\Delta-k$ on every $k$-face and
$\Delta-O(\sqrt k)$ at its center. On the $k$-skeleton for
$1\le k<\Delta$ this forces a [corner span of dimension at
least $k+1$ on one face](Residual-Faces.md#an-image-dimension-test),
even for the analogous multilinear maps uniformly within the
stated tolerance. Checked the product estimate, conditional
opposite transversals and sphere projection at `89dd791b1`.
The next question is whether one can protect the norm on a
whole skeleton up to dimension comparable to $\Delta^2$.

## Tracking a pair through changes of multiplicity

When only $4211$ and $5111$ occur and no two $4211$ members
are adjacent, [a direct argument](Isolated-4211.md#the-result)
also forces 90 sites of each color. Its main tool is
[propagation through a step preserving the large color](Isolated-4211.md#propagation-through-an-unchanged-edge).
The [local computation](Isolated-4211.md#the-local-computation)
uses just 36 orbits and 557 calls, replayed at `099e905e4`.
The [least profile proof](Minimum-Profile.md#the-results)
already handles general mixtures of these two profiles.
Try transporting the pair across $3311$.

The independent reading through `38cf27b6c` also checked the
[dyadic estimate](Dyadic-Intervals.md), [local transfers](Local-Transfers.md)
and [residual potentials](Residual-Potentials.md), including the
use of a single correction choice at opposite edges.

## Pointwise separation survives local choices

Leave at most one changed sign unpaid on each matching edge and
project this signed edge vector onto gradients. With a common
choice on opposite edges the mean-zero primitive $u$ is odd and
[$\langle f,u\rangle\ge N-2ns$ at every corner](Residual-Potentials.md#pointwise-separation-without-consistent-assignments).
By [choosing the most frequent available change](Residual-Potentials.md#selecting-the-unpaid-change),
the primitive using only edge labels seen on more than $T$
directions at an endpoint loses $O(n^{5/12}T^{1/12})$ in
mean total absolute error. At $T=n^{1-\delta}$ this saves
a power. Checked the noise integral and
[energy bound](Residual-Potentials.md#energy-of-the-failure-to-be-a-gradient)
against the local assignment and cube arguments at `e77b9cb70`.
It remains to control a real odd primitive of sparse signed
coordinate steps. Squared gradient error alone does not give
the required estimate on the sum of absolute values.

## A single 3221 member and the mixed large profiles

In a proper four-coloring of the five-sets on twelve points,
[one rainbow member of profile 3221](Minimum-Profile.md#the-results)
forces at least 90 sites of each color. The same holds for any
nonbipartite component mixing $4211$ and $5111$ alone. Take
the [least profile](Minimum-Profile.md#which-profile-to-choose)
and assign [integer prices to incompatible choices](Minimum-Profile.md#a-price-for-a-pair-of-incompatible-choices)
after grouping binary lists into their two possible orientations.
The [checks](Minimum-Profile.md#replay) at `00e9a707a` used
6,684,205 and 189,775 full word patterns. The last case for
intersecting misses is $3311$ in every nonbipartite component.
Run [the checker](minimum_profile.cpp) with argument `3311`.
The case of disjoint misses remains separate.

## How many changes can escape the moving labels?

On any fixed set of $r$ matched pairs, a uniform transversal
has a [shortest Johnson path to its complement](Local-Transfers.md#a-path-bound-with-fixed-pairs)
with $O(\sqrt r)$ changes on average for any binary coloring,
using just one full pair and one empty pair at intermediate steps.
On a random matching, [a local fitting theorem](Local-Transfers.md#the-local-estimate)
assigns any symmetric sublist of changes of multiplicity at most
$T$ to the available missing owner slots, with
$O(n^{1/3}T^{2/3})$ expected exceptions. At $T=n^{1/7}$ the
unassigned changes and the sum of square roots for the heavy
changes at the charged ends both cost $O(n^{3/7})$ on bad steps.
Checked against the sphere coupling at `42b4eca74`.
[Opening the tested direction](Local-Transfers.md#which-changes-persist-under-noise)
multiplies the discrepancy by its exact opening probability.
The key gap is consistency between these local assignments
on parallel edges. The power saving is local so far.

## At least 75 misses on twelve points

The unmarked minimum for three intersecting families of
five-sets now lies in **[75, 90]**. [The lower bound](Seventeen-On-Cube.md#theorem)
allows arbitrary misses. The [shared exclusion charge](Seventeen-On-Cube.md#multiple-witnesses)
pays once across all witnesses forbidding one color at one
outside site. The [combined replay](Seventeen-On-Cube.md#replay)
of `c12bbc8fa` checked 85,014,496 assignments and all their
required branches. No second empty palette survived. The
[upper bound](Odd-Split.md#a-sharp-loss-on-a-single-layer)
is unchanged. At `132d83e15` the next minimum matching case
is 18. Try certifying the extra outside misses by using
several second matchings together. The separate [marked
bound](Matching-48.md#the-bound) remains 48.

## Alternation at profile 4211 and a second matching test

If every rainbow four-set of a proper four-coloring has profile
$4211$, [every color occurs at least 90 times](Rainbow-4211.md#the-result).
Under a smaller count the large colors would alternate on
every walk, contradicting [reversal](rainbow-pairs.md#theorem).
Replayed all [35,153 neighborhoods](Rainbow-4211.md#replay)
at `2c7eee48c`. Next allow mixed profiles on the same component.

For arbitrary multisets of losses, [a conditional bound of
52](Layer-Return.md#the-conditional-bound) follows if every matching
retaining at most eleven losses contains a ten-site layer. This
hypothesis is established [through ten](Matching-46.md#the-two-bounds).
The [second change of reference](Layer-Return.md#using-the-change-twice)
forces 53 whenever the minimum is at most eleven under the full
hypothesis. Both small tables passed [replay](layer_return.py).
The eleven-loss hypothesis still needs the nonlinear sign test.
The [unconditional marked bound](Matching-48.md#the-bound)
remains 48 at this checkpoint.

## Dyadic comparison at the logarithmic endpoint

The exact marked price is $W+2d+2$ up to
$\min(k,|\operatorname{supp}e|)\le c d^2\log d/(\log\log d)^{10/3}$
for arbitrary nonnegative integral point weights and sufficiently
large $d\le k$. [The uniform excess bound](Dyadic-Intervals.md#the-bound)
is $O(\sqrt{m/\log m}(\log\log m)^{5/3})$.
[Telescope the ordered changes on sibling intervals](Dyadic-Intervals.md#telescoping-on-two-intervals),
[keep the width of the interval](Dyadic-Intervals.md#what-an-interval-saves)
even for a witness on an opposite bad edge, and
[contract simultaneous phase gradients](Dyadic-Intervals.md#contracting-the-simultaneous-phases)
by random signs before taking the maximum. Checked the two
noise ranges and witness assignments against the directional
proofs at `81de17561`. The remaining factor $K$ in the
largest product costs comes from summing the terminal slots
of the comparison. Next try paying just for terminal slots
on which the two patterns still agree in their prefix.

## Quantitative logarithmic range

[The endpoint estimate](Endpoint-Log-Range.md#the-result)
gives $(N-2ms)_+\ll \sqrt{m/\log m}(\log\log m)^3$ uniformly in
$s$. Thus on $2k+2$ points the exact price $W+2d+2$ holds up to
$\min(k,|\operatorname{supp}e|)\le c\,d^2\log d/(\log\log d)^6$
for all sufficiently large $d\le k$. At `bab5173dd` the
[adaptive recurrence](Adaptive-Slices.md#incoming-errors-and-tails)
gives [uniform moments up to order $\lfloor(\log\log n)/4\rfloor$](Endpoint-Log-Range.md#moments-at-growing-orders).
This absorbs long steps while the
[directional estimates](Endpoint-Log-Range.md#rates-in-the-directional-argument)
use noise on scale $(\log\log n)^{5/4}/\log n$.
The next target is a genuine power gain. The
[large switching examples](Switching-Owners.md#sharpness-of-three-estimates)
explain why this will require using more structure.

## Every logarithmic exponent below one

For every fixed $a<1$ and sufficiently large $d\le k$ the marked
price on $KG(2k+2,k)$ is exactly $W+2d+2$ when
$\min(k,|\operatorname{supp}e|)\le d^2(\log d)^a$.
[The binary-label bound](Full-Log-Range.md#the-theorem)
is uniform in the common star multiplicity. The key is to
[split the residual by its output direction](Directional-Residuals.md#the-split-residual).
A rare output survives the first inverse Laplacian but disappears
under noise in the second test. An
[exact primitive for one slot](Directional-Residuals.md#strong-sample-moments-of-potentials)
controls sample moments and a
[symmetric product correction](Full-Log-Range.md#a-symmetric-correction-of-the-product)
removes products on adjacent edges. Checked against the mixed
area and two-thirds proofs at `76a1c02de`. Next quantify the
growing moments at the endpoint, then look for the integrality
lost in charging switches individually.

## Two protected colors without balance

In a proper four-coloring on twelve points, if two names always
have at least two representatives in a component with no balanced
member, [one name is a fixed singleton](Pinned-Singleton.md#the-dichotomy)
or the two possible singleton types alternate on a bipartite
component. The [local lemma](Pinned-Singleton.md#two-common-representatives)
uses common representatives even at the ends of a long path.
At `700d6a7b8` I checked [2,821 endpoint patterns and 4,800
contradictions](pinned_singleton.cpp). Odd interlacing parity
therefore gives a [reduction to eleven points](Pinned-Singleton.md#the-eleven-point-reduction)
and at least 90 sites of the fixed name. To get 90 for every
color, count each three-color shadow there with profiles
$3,3,1$ and $4,2,1$ allowed in addition to $3,2,2$.

## Every counterexample with intersecting misses needs four representatives

In a proper four-coloring of $KG(12,5)$, if no rainbow four-set
has more than three representatives of any color, then
[each color occurs at least 90 times](Limited-Rainbows.md#the-result).
Start at a four-set with lexicographically largest profile and
[propagate its bound at all new rainbow four-sets](Limited-Rainbows.md#propagating-the-maximum-profile).
The [replay](Limited-Rainbows.md#replay) at `96c4b799f` took
only 217 recursive calls beyond propagation and binary lists
in the two cases $3221,3311$. For intersecting misses the
only remaining profiles for the maximum are $4211$ and $5111$,
without a balanced member anywhere. Next exploit transitions
between different profiles.

## The most uneven profile on an entire component

If every member of a connected nonbipartite rainbow component
has extension counts $(5,1,1,1)$ in some order, the
[component is the whole four-layer of a nine-set](Rainbow-5111.md#the-result)
and every color occurs at least 126 times. The
[change of large color gives a matching cut](Rainbow-5111.md#a-cut-of-the-odd-graph)
in $KG(9,4)$. Its spectral bound forces both sides to have
size 63, which is incompatible with the colors of the neighbors
of one exchange. Checked against the balanced and reversible
cases at `4781fda13`. Next test an edge from this profile to
another one.

## One balanced four-set suffices

In any proper four-coloring of $KG(12,5)$, if one four-set
sees each color twice, [every color occurs at least 90 times](Balanced-Neighborhood.md#the-theorem).
This treats intersecting misses with such a four-set even in
the presence of blank six-sets. I replayed the
[1,203,484 local cases](Balanced-Neighborhood.md#four-functions-on-a-cube)
at `01d60fdce`. Only seven need splitting and the
[two integer price tables](Balanced-Neighborhood.md#edge-prices-in-two-cases)
give at least 92 and 105. What remains for intersecting misses
is the case where every rainbow four-set has a singleton,
possibly of different colors at different members. Count
which assignments to the four interior points can extend to
all neighboring four-sets subject to that restriction.

## Two thirds unconditionally

For arbitrary nonnegative integral point weights of sum $W$
the exact demand price for $d+e(S)$ on $KG(2k+2,k)$ is
$W+2d+2$ throughout
$$
 \min(k,|\operatorname{supp}e|)
   \le c\,d^2(\log d)^{2/3}/(\log\log d)^6
$$
for an absolute $c>0$ and sufficiently large $d\le k$.
[Two rounds of grouping](Two-Thirds-Range.md#the-theorem) give
the previously conditional exponent without any assumption on
repeated changes. [Smoothing within the winding inequality](Two-Thirds-Range.md#smoothing-inside-the-winding-test)
gains a square root in noise time. A [conditional increment bound](Two-Thirds-Range.md#moving-a-random-potential-through-noise)
allows one factor of the mixed area to stay an original reading.
Checked the directed field, second norm and rate estimates against
the proofs through `8b67cd9c8`. Next reduce the cost of multiplying
a phase error by the number of active changes. The same revision
includes [degree five at price three](../five-prescribed.tex#L3-L11)
for both prescribed fractions and sharp denominator growth.

## Half a logarithm for arbitrary marks

For every fixed $a<1/2$ and all sufficiently large $d\le k$,
the [exact price](Half-Log-Range.md#the-bound) for $d+e(S)$ on
$KG(2k+2,k)$ is $W+2d+2$ if
$\min(k,|\operatorname{supp} e|)\le d^2(\log d)^a$.
The point weights are arbitrary nonnegative integers of sum $W$.
[Mask good changes](Masked-Speeds.md#scores-for-masking-labels)
when they predict a rare moving error under noise. The
[smoothed square assignment](Masked-Speeds.md#smoothing-the-persistent-assignment)
is small even in second norm. Taking
[two exact gradients](Half-Log-Range.md#a-product-of-two-potentials)
then avoids paying for repeated moving errors in the mixed area.
Checked against the adaptive and centered arguments at `7c9737eb1`.
The obstacle to increasing $a$ is the product of two residuals
from exceptional squares and the cost of active bad witnesses.

## Protecting two colors at one balanced member

For intersecting misses, if a rainbow component has a balanced
member and two colors which are never singletons on it, there
are [at least 90 misses](Two-Flexible.md#the-result).
[At the balanced member](Two-Flexible.md#the-protected-colors-at-a-balanced-member)
the representative of a protected color is fixed or switches
with one other color by parity. Across an edge to an unbalanced
member this [propagates through a regular bipartite graph](Two-Flexible.md#propagating-the-protected-pairs).
At `7b8130f7d` I checked both lists of omitted pairs in the
six-point calculation and the counts of distinct extensions.
Any remaining counterexample has at least three possible
singleton colors in each component with a balanced member,
or must avoid balance there altogether.

## A parallel change forced by large excess

On an adaptive restriction, count a bad step next to a good
one only if the **same** moving error changes on both parallel
edges. Group the two raw label witnesses and sum the square
roots of their multiplicities to get $Z$.
[Persistent changes](Persistent-Changes.md#a-necessary-obstruction-to-the-two-thirds-range)
give $\Delta\ll\sqrt n\, (1/\log n+\mathbb E Z/n)^{1/3}
(\log\log n)^4$. Thus $\mathbb E Z=O(n/\log n)$ would give
every logarithmic exponent below $2/3$ in the marked range.
[Two orders of changing the bits](Persistent-Changes.md#comparison-on-short-steps-of-arbitrary-shape)
allow tree cancellation on arbitrary short steps.
The [switching example](Persistent-Changes.md#what-the-switching-example-forces)
excludes the required bound on $Z$ from the moment hypotheses
alone. The next test is whether averaging on a neighborhood
removes repeated contributions to the mixed area.
Checked through `418a2ea73`, including the [degree-six
prescription of every fraction](../six-prescribed.tex#L3-L12)
at price three and optimal leading order.

## Two pairs of rainbow colors

For intersecting misses a [split into two pairs of colors](Two-Rainbow-Blocks.md#the-test)
with at most one shared point in a nonbipartite component
forces 90, even with blanks. This includes two fixed singleton
parts. In arbitrary rank such a split [factors the system](Two-Rainbow-Blocks.md#factoring-two-groups).
In a reversible binary factor on $2k$ points the
[shadow of each color](Two-Rainbow-Blocks.md#one-color-of-a-reversible-binary-system)
has size at least $\binom{2k}k/2-M_3(2k,k)$, since the omitted
sites have monochromatic closed Johnson neighborhoods and
form a 3-intersecting family. Checked against the binary
integration and equality cases at `45e48b3ae`. The remaining
cases must allow multiple support intersections for every
such split.

## Every rainbow component needs two singleton colors to beat ninety

For pairwise intersecting misses on twelve points, [a single
possible singleton color in any component](Distinct-Extensions.md#consequence-for-ninety-misses)
already gives the sharp **90**, including blank six-sets.
[On eleven points](Distinct-Extensions.md#the-sharp-bound-on-eleven-points)
every name in a reversible system of four-sets with exterior
sizes $3,2,2$ in any order gives **90 distinct five-set extensions**
or more. Equality forces the $5,3,3$ product. No consistent
extension labels are needed there. The [repeat count](Distinct-Extensions.md#counting-repeats)
bounds the second moment by counting directed exchanges,
then reverses transitions with both reference orders.
Checked at `ba00151b2` on [6,573 matrices](distinct_extensions.py).

For consistent proper labels the independent
[shorter certificate](Rainbow-Shadow.md#an-integer-certificate-for-1)
needs only 96 charges of denominator 60. [Checking 3,588
matrices](rainbow_shadow.py) at `14a0dab44` gives just 36 tight,
all preserving the common exterior colors. [Opposite choices](Rainbow-Shadow.md#two-opposite-choices-at-a-balanced-member)
locate two singleton colors at a change from a balanced profile.
A direct injection from projected rainbows fails by the
[93-miss example](Projection-Counterexample.md#the-example).
Next try two possible singleton colors, and vary the exterior
profiles in the distinct extension bound. Disjoint misses
remain open.

## Balanced rainbow systems in every dimension

[A connected reversible system on $3c$ points](Paired-Rainbows.md#a-product-theorem-in-arbitrary-dimension)
of $c$-sets with two representatives per color is exactly a
product of triple blocks and six-point blocks. On a triangle
of disjoint members an interchange can only transpose two
colors, and [the resulting matching persists](Paired-Rainbows.md#the-matching-is-independent-of-the-triangle).
No interlacing premise is needed. For pairwise intersecting
misses on twelve points this gives [at least 90](Paired-Rainbows.md#the-sharp-ninety-for-a-balanced-component)
as soon as one four-color component is balanced, even with
blanks. At `75fa13452` the four-color local calculation also
gave exactly ten possibilities with the first labeling fixed,
one per matching. A counterexample now requires a singleton
in every component. The next test is a component with
singletons of only one color.

## When the missed sites form a fourth color

With intersecting misses, [the fourth-color test](Separated-Four.md#the-test)
gives **90** whenever the fourth color shares at most one exterior
point with all the ordinary colors in one component of odd
interlacing parity. The ordinary colors may mix freely. Blanks
are allowed. In the only possible shortfall, a
[nine-point gap](Separated-Four.md#a-gap-on-nine-points) forces
four triple blocks. The visible 81 misses then force
[nine more](Separated-Four.md#nine-further-misses).
The [integer check](separated_four.py) tested all 1,734 matrices
at `1fa6fe52a`. The next obstruction is mixing of the missed
color with ordinary colors at several points.

## Conditional error counts at every fixed moment

[Adaptive restrictions](Adaptive-Slices.md#result) fix at most
$O_\delta(m^{1/2+\delta})$ points for each fixed $0<\delta\le1/4$.
The mean endpoint loss is $O_\delta(m^{1/4+5\delta/8})$.
On the same free slice the error count has every fixed moment
norm $O_{\delta,q}(\sqrt{n/\log n})$, and the **unclipped**
movement on bad directions has that second-moment bound.
[Balanced projections of correlated signs](Adaptive-Slices.md#two-sampling-facts)
give a hypercontractive coupling with short paths.
[A tail bound for incoming errors](Adaptive-Slices.md#incoming-errors-and-tails)
prevents rare slices from using up the first moment. Checked
at `0c78a56f2`. The next question is how to cancel the movement
on edges where just one owner changes.

## Four points give three tests on the same integer

[Every twelvefold matching cover](Matching-52.md#an-abstract-covering-theorem)
needs **52** five-sets, allowing repetitions. In a count with
two prescribed edges subtract the two individual edge scores.
[The remainder](Matching-52.md#a-common-quantity-on-four-points)
depends only on the four-set and has known residue modulo four.
Its lower bounds for all three splittings together eliminate
every one of the 22 possible degree tables at size 51.
[Replay](matching52.cpp) checked at `4f972fe27`. To apply the
bound to arbitrary marked losses, account separately for
matchings retaining only ten or eleven losses.

## Blank six-sets and a limit of projection counting

For intersecting misses [assignment at blanks](Blank-Sixes.md#a-replacement-for-local-coverage)
extends the sharp local separation test whenever a blank can
receive a color avoided by disjoint sites. It suffices that each
blank six-set meets at most seven misses in four points. The
[simultaneous recoloring](Blank-Sixes.md#satisfying-the-lists-simultaneously)
preserves every miss. Blanks with more neighbors and all three
colors forced still need attention. A different shortcut fails.
[One example with 93 misses](Projection-Counterexample.md#the-example)
has 99 to 123 projected rainbow four-sets, whatever point one
deletes. Even [paying by exterior choices](Projection-Counterexample.md#counts-and-weighted-contributions)
can leave only $79.5$ in a projection. Both embedded counts
replayed at `4b63400fe`. Any such proof of 90 needs to account
for the recipients lost under projection, or to use more than
one projection.

## Which errors can actually cost excess?

[Correcting the owners](Correcting-Owners.md#a-criterion-in-terms-of-uncancelled-changes)
allows any Hamming contraction of the error vector, shared between
opposite free halves, to be added modulo two to the remaining labels.
The endpoint inequality loses only the paid path cost. If the mean
clipped movement left on bad edges is $b$, the excess is
$O(\sqrt n\,((\sqrt{t+1}+b)/\sqrt n)^{1/3}\log^4 n)$ on $2n$
free and $2t=o(n)$ paid points. The
[direct criterion](Correcting-Owners.md#a-criterion-directly-on-the-corrected-patterns)
also permits reclassifying edges at a cost for alternating squares.
It [removes the entire obstruction](Correcting-Owners.md#the-switching-example-after-correction)
on the known example with switching owners. Checked against the
mixed area and centered phase arguments at `a9f102218`. The open
step is to find such cancellations in every near-extremal list or
prove that persistent failure reduces its antipodal distance.

## A necessary mixing pattern for fewer than ninety

With intersecting misses and at least one colored five-set in
each six-set, [local separation of one color](Transfer-Cuts.md#the-theorem)
gives the sharp **90** on twelve points. In every component
admitting an odd crossing walk, join colors that occur on swaps
from the same miss at the same deleted point. An exception needs
this three-vertex graph to be connected in **every** such
component. [Transfers](Transfer-Cuts.md#the-effect-of-a-transfer)
can change the blocks. The proof [fills the missing incidence
equations](Transfer-Cuts.md#filling-the-missing-terms) by integrating
a Boolean function on two shadows. At `ae02ef0f1` the [replay](transfer_cuts.py)
leaves 11 ordered pairs of compatible cuts and checks 5,303
shifted families. The connected case, blank six-sets and disjoint
misses remain the targets.

## Arbitrary lists and a sharp example for the owner errors

[Preassigning the slots](Arbitrary-Paid-Lists.md#assign-a-slot-before-sampling)
allows any finite number of additional labels in the free collision
theorem. In particular a polynomial saving in the total error on
the designated labels outside a polynomially sparse exceptional
set gives a [polynomial saving in the excess](Arbitrary-Paid-Lists.md#a-bound-from-arbitrary-accurate-designations).
Only the free errors and the cost of the paid path enter.
But [switches of owners](Switching-Owners.md#sharpness-of-three-estimates)
realize the $\sqrt{m/\log m}$ scale for both the errors and the
bad changes even at excess one. [The square count](Switching-Owners.md#two-transverse-changes)
is sharp for every assignment to corners. At `695b10351` a
promising distinction is the cost **after integration** or the
net cost of a temporary change of owner. A better general estimate
on the uncorrected assignment is ruled out.

## Two proofs of the one-third range

[Independent common complements](Complemented-Slots.md#result)
give a second proof of the same $a<1/3$ range as the centered
comparison below. Here all coefficients remain integral. An
[estimate at both endpoints](Complemented-Slots.md#assigning-a-product-to-an-endpoint)
bounds the product of an edge error with a full square
circulation, and [moments up to order $\log\log m$](Complemented-Slots.md#large-moments-of-the-potential)
allow the good part to be integrated against a rare error.
At `ec77e5d71` both proofs pay a cubic power of inverse separation
times the normalized owner error. The next objective is to
improve that owner estimate or remove the cost of the bad edges.

## A logarithmic exponent of one third in the price range

[Centered comparison](Centered-Comparison.md#the-price) gives
$\Delta_+\ll\sqrt m\,(\log\log m)^3/(\log m)^{1/6}$ for antipodal
binary labels under the edge bound $2s+1$. Thus the exact price
$W+2d+2$ holds on $KG(2k+2,k)$ for sufficiently large $d\le k$
when **$k$ or the number of weighted points is at most
$d^2(\log d)^a$ for any fixed $a<1/3$**. The earlier exponent was
$1/12$. [Both paths to the far corner](Anchored-Products.md#paying-for-the-far-corner)
keep the first-moment rate for mixed areas. [A common base corner](Centered-Comparison.md#simultaneous-control-of-the-phases)
preserves the joint integer phase even with fractional coefficients.
At `d5a5c9fed` the [checks](centered_comparison.py) cover six slots,
200,704 elementary step pairs at that size and 27,783 square bounds.
Next sharpen the small owner error bound or the cost of activations
near complementary collisions. Uniformity for bounded $d$ remains open.

## One separated color suffices

Under intersection of the misses and coverage of each $(k+1)$-set,
[one exterior color sharing at most one point](Separated-Support.md#the-bound)
with the other two in a component with an odd number of crossings
gives at least $\min_p\binom{2p+1}{p}D_2(k-p)$ misses, where
$D_2$ is the two-color deletion number on an odd ground set.
This gives **90** at rank five. The [incidence graph proof](Separated-Support.md#crossings-in-the-second-block)
integrates a two-coloring on consecutive middle layers. The
[local alternative](Separated-Support.md#weaker-local-tests) needs
monochromaticity only on realized swaps. Checked against
`d5a5c9fed`. A rank-five exception under these assumptions must
mix every color on at least two exterior points and allow two
realized swap colors at some fixed deletion.

## Three matching averages raise the marked bound to 48

On twelve points at demand $1+e(S)$ a saving costs
[at least 48 losses](Matching-48.md#the-bound) for every weight vector.
If one matching retains exactly ten, its layer forces **49** by
[three explicit averages](Matching-48.md#three-averages-around-a-layer).
Otherwise any [elevenfold cover](Matching-48.md#an-elevenfold-cover-needs-48-sites)
already costs 48 by two row congruences. The [integer replay](matching48.py)
checks the averaging identity on 600 sites. Checked against
`d6e842b32`. Next determine what eleven losses on one matching
force and exploit simultaneous realizability across matchings.
The global target remains 90.

## From a colored row to the sharp count

[Monochromatic swaps](Monochrome-Swaps.md#the-theorem) give
the sharp **90** for an unmarked partial three-coloring of
the five-sets of twelve points with intersecting misses, at
least one colored site per six-set, and a single forced color
on swaps out of each point at each active miss. This includes
an equality example with **no private face anywhere**. The
[odd walk](Monochrome-Swaps.md#an-odd-walk-before-assuming-monochromatic-swaps)
and [product argument](Monochrome-Swaps.md#products-of-swap-components)
work in all ranks. The [finite test](Monochrome-Swaps.md#the-finite-test-at-rank-five)
replays with 648 states and 30 loops. Starting from `07feae53f`,
the next local obstruction is a [nonconstant forced row](Monochrome-Swaps.md#the-remaining-local-obstruction)
in a Gallai coloring. Disjoint misses, blank six-sets and
the general marked interval $[46,90]$ remain open.

## A finite antipodal estimate on the sphere

[Quantitative sphere theorem](Quantitative-Sphere.md#a-finite-estimate).
If the weighted speed has bounded sixteenth norm up to an $O(x^{32})$
error in second norm and all products $g\,dh$ of bounded-coefficient
readings are within $O(x^{32})$ of exact forms in first norm, a fraction
$\gg x^{16/7}$ of antipodal pairs are closer than $x/2$. The
[smoothed winding number](Quantitative-Sphere.md#winding-with-a-smoothed-pole)
replaces compactness. Zero winding on small faces permits a graph map
even when the absolute area is uncontrolled. Checked against `c4a0907a6`.
The independent discrete estimate at `07feae53f` gives a stronger
palette rate than direct Gaussian replacement here. Next reduce its
expansion cost by averaging independent flips of the comparison bits.

## An explicit gain over the quadratic range

[Independent subset parities](Power-Log-Range.md#the-bound)
give a uniform bound
$$
       (N-2ms)_+
          =O\left(\sqrt m\,(\log\log m)^3/(\log m)^{1/24}\right).
$$
The exact marked price on $2k+2$ points at demand $d+e(S)$
therefore holds for **$k$ or the number of weighted points at
most $d^2(\log d)^a$ for each fixed $a<1/12$**, when $d$ is
sufficiently large. The proof tracks [large lists](Power-Log-Range.md#uniform-estimates-for-large-lists)
and [the cost per product](Power-Log-Range.md#rate-for-integrating-each-product).
At `0f90f609e` the remaining losses include the number of terms
in the polynomial comparison and the entropy estimate on the
small owner errors. A power saving in $m$ remains open.

For the stronger question of a one-change geodesic,
[centered rows](Centered-Rows.md#four-labels-with-exact-complement-symmetry)
give complementary four-valued costs under failure,
[a joint law for successive rows](Centered-Rows.md#coupling-the-rows-through-a-common-edge)
and a [variance bound](Centered-Rows.md#a-variance-bound-tying-the-sides-together)
for every profile function. The first open dimension here is fourteen.

## A discrete proof of complementary collisions

[Mixed winding](Mixed-Winding.md#result) gives a lower bound
$c\epsilon^2/\log^2(2/\epsilon)$ for the limiting proportion
of complementary pairs whose remaining patterns are closer
than $\epsilon\sqrt n$. Here the number of remaining labels is
$O(\sqrt n)$ and the $s$ designated labels at each point have
total error $o(\sqrt n)$. The lower bound is independent of the
constant in the number of labels. This is a second proof of
[the superquadratic range](Beyond-Square-Root.md#the-price-consequence).
The [integer comparison](Mixed-Winding.md#an-integer-comparison-of-two-patterns)
splits its mixed differences into products using disjoint sampled
slots. One correction handles both [area](Mixed-Winding.md#cancellation-on-a-product-of-trees)
and edge parity. At `c4a0907a6` the
[finite tests](mixed_winding.py) include 102,400 pairs of walks
on three slots. Next use independent random subset parities in
place of individual samples to make the gain quantitative.

## Reduction to a collision on a free slice

[Paid slices](Paid-Slices.md#the-reduction) show that excess
$\epsilon\sqrt m$ forces near-separation at complements on a slice
with $s$ accurate designated labels per point. Only
[endpoint errors](Paid-Slices.md#only-the-endpoint-errors-enter)
are needed on the paid ground. On the free slice, a
[mutual change count](Free-Squares.md#incoming-and-outgoing-errors)
controls errors arriving from the opposite ends of edges.
[Assigned corners](Free-Squares.md#cutting-off-the-edge-field)
and [all corners](Free-Squares.md#a-bound-at-the-natural-corners)
give different estimates for the same circulation.
[Splitting the noise integral](Mixed-Lift.md#the-potential-and-its-integer-values)
combines them into an approximate integer potential with small
error in the full edge difference. The
[mixed area formula](Mixed-Lift.md#a-mixed-area-formula)
integrates products on independent sublists. At `e267dc245` the
next step is to cancel the winding of the two complementary
patterns using only products of this kind.

## Every fixed multiple of the quadratic range

**[The marked price](Beyond-Square-Root.md#the-price-consequence) is
$2d+2+W$ on $KG(2k+2,k)$ whenever $k\le C d^2$ or the weights
are supported on at most $C d^2$ points**, for any fixed $C$ and
all sufficiently large $d$. More generally, the uniform excess of
antipodal labels under the edge bound $2s+\mathbf1_{\rm cut}$
is $o(\sqrt m)$.

[Two different thresholds](Beyond-Square-Root.md#separating-the-marked-points)
pay only endpoint errors on the marked coordinates and give rare
errors on the remaining slice. [The collision theorem](Gaussian-Collision.md#a-cube-theorem-without-antipodality-of-the-labels)
works even for labels without antipodality. Small circulation
at assigned corners gives [approximate potentials](Gaussian-Collision.md#an-approximate-potential-on-the-cube).
[Gaussian replacement](Gaussian-Collision.md#transferring-the-potentials)
and [the sphere argument](Gaussian-Collision.md#rank-one-and-a-neighborhood-of-a-collision)
force a positive proportion of close opposite pairs.

At `855ede8ab` the [checks](collision_checks.py) verified 888 admissible
square charges, the two-transversal spectrum through six pairs,
the potential identities and balanced sampling through dimension 44.
This is an asymptotic proof. The next target is an explicit gain
over $\sqrt m$, or a new argument at fixed $d$.

## One change on thirteen-sets and sharp robustness with exceptions

[Clipping while keeping parity](Thirteen-Signs.md#the-modified-cost)
proves that in **every antipodal signing** of the thirteen-sets
of 26 points more than $3/125$ of starts admit a one-change
geodesic to their complement. I replayed the
[certificate](Thirteen-Signs.md#replay) at `140e7cd88` with
undefined-behavior checks, including all 2,556,550 diagonal lists.
At dimension fourteen failure would force a positive frequency
of changes at **each pair** of coordinates.

[Projecting misses](Projecting-Misses.md#results) proves
the sharp unweighted 90 for intersecting misses with a colored
site on every six-set if the active misses without a private
face share a point, or if there are at most nine of them.
The [alternating matrix](Projecting-Misses.md#an-alternating-matrix-on-the-active-misses)
explains how several exceptions must overlap.
[Equality](Projecting-Misses.md#all-equality-patterns-with-a-common-exceptional-point)
allows whole layers to move in one block, including examples
with no common spare. The [off-point test](Projecting-Misses.md#a-version-allowing-some-disjoint-misses)
also handles some disjoint misses. Still open are arbitrary
disjoint misses and large exceptional families.

## A ten-loss classification and a 46-loss lower bound

[Forty-six](Matching-46.md#the-two-bounds) is now necessary for
a saving against $1+e(S)$ on twelve points at rank five, counting
all missing incidences. [Restoring every tie](Matching-46.md#restoring-every-tie)
in the matching test gave 282 optimal reductions, each an entire
distance-two layer on five pairs. The new
[triple count](Matching-46.md#a-charge-on-triples) and a
[positive semidefinite kernel](Matching-46.md#there-are-too-few-eligible-triples)
rule out 45 losses. Checked at `18b0b57c6` with all
4,221 sign orbits, including the large parity orbit. At 46
the average alone no longer forces a tight matching. Next use
congruences in the completions of three prescribed pairs.

## A first-moment test for the distance from stars

[Owner winding](Owner-Winding.md#the-bound) bounds the remaining
number of labels by $O(1+A+Q+m^{1/4}\sqrt{A+Q})$ after removing
any labels approximated by signed point indicators. Here $Q$ is
their total error probability and $A$ counts unfilled point slots.
One can instead use [the probability of staying fixed on swaps at the owner](Owner-Winding.md#a-test-using-just-the-swaps-at-each-owner).
[Assigning each square to a single corner](Owner-Winding.md#moving-a-square-charge-to-one-corner)
allows an arbitrary choice of the corner while retaining the square
root inside the average. At `18b0b57c6` the [checks](owner_winding.py)
covered all 4,096 local angle patterns and the projection identity.
This gives $o(\sqrt m)$ excess if $A+Q=o(\sqrt m)$, in particular
when the near-point labels in the [owner estimate](Concentrated-Owners.md#the-reduction) fill all but
$o(\sqrt m)$ slots. Next isolate squares touching unfilled slots
and use the marked weights on them.

## The two cliques double the asymptotic rank range

[Comparing both cliques](Two-Sphere-Rows.md#the-bound)
gives a mean of at most $(\sqrt\pi/2+o(1))\sqrt m$ changes for
arbitrary signs. The [finite comparison](Two-Sphere-Rows.md#the-finite-comparison)
also bounds any nonnegative weighting of the sphere increments
of the excess palette metric. The two imbalances are independent
given the edge because one samples its common intersection and
the other samples outside its union. This proves the marked
price for $k+1\le(16/\pi-o(1))d^2$ on $2k+2$ points or
$(32/\pi-o(1))d^2$ marked points in any rank.

[An asymmetric quadratic correction](Twelve-Signs.md#a-quadratic-choice-on-the-two-cliques)
proves a one-change geodesic for **all antipodal signs** on
twelve-sets of 24 points. At `223c95cac` the
[replay](twelve_signs.py) gives the mean bound
$10022/14157+21667/9504<3$. The next sign dimension is thirteen,
where the palette comparison already gives the marked price.

## How many labels can be far from points?

[Concentration of owners](Concentrated-Owners.md#the-reduction)
gives $\sum_c q_c\sqrt{\log(1/q_c)}=O(\sqrt m)$, uniformly
in the number of stars. Here $q_c$ is distance in probability
to the nearest signed point for an antipodal label, and
the palette has $N\ge 2ms$ names with edge distance at most
$2s+1$. In a [matrix of exchanges](Concentrated-Owners.md#a-matrix-of-changes-at-one-vertex)
one label accounts for all but two of the clean nonempty
entries in each row, and likewise in columns. This pays for
[small-set expansion](Concentrated-Owners.md#small-sets-in-the-matched-cubes)
on random matched cubes. At `44f72975e` the resulting problem
has $O(m^{3/4})$ labels and $O(m^{3/4})$ weighted points, plus
errors of total mean $O(\sqrt{m/\log m})$. To break the
square-root barrier it would suffice to lift low-change paths
without amplifying those errors by more than a bounded factor.

## A winding test for simultaneous changes

[Cube winding](Cube-Winding.md) takes any two antipodal binary
labels on the balanced slice and **any** fixed perfect matching.
The mean square root of the number of matched squares seeing a
simultaneous Johnson change is at least $4\sqrt2/\pi^3$.
The [dimension-free estimate for edge fields](Cube-Winding.md#a-cube-estimate-for-forms)
uses Walsh averaging and Bessel's inequality before taking the
dual. [For a sublist](Cube-Winding.md#a-consequence-for-multiple-labels)
this controls the number of names in terms of simultaneous changes
and of distinct label pairs near one vertex. At `7398dad51`
the missing step is to control the latter term for nonpoint labels.
An arbitrary list of distinct point names illustrates the problem
with counting simultaneous changes alone. The
[mixed winding estimate](Cube-Winding.md#keeping-the-exact-coefficient-on-sparse-squares)
now charges one class of winding squares at sharp unit cost
and the rest by the mean square root, with an arbitrarily
small loss on the left. At `6186af28b` the next problem is to
split the changes according to how close the labels are to points.

## Rank twelve on 26 points and the five-cube bound

[Thirteen-sets](Thirteen-Cubes.md#price-at-rank-twelve) gives
$26q-2r+W$ at every fold $12q-r>0$, $0\le r<12$, on 26 points.
The [metric inequality](Thirteen-Cubes.md#the-metric-inequality)
couples all sixteen diagonal costs to the ten four-faces, with
[opposite corrections](Thirteen-Cubes.md#individual-diagonal-constraints)
on faces counted twice. At `56c7788c5` I checked the local
inequalities with undefined-behavior checks, then replayed
[the final certificate](Thirteen-Cubes.md#integer-replay) with
explicit parity and spectral assertions. All 2,615,062 lists passed.

[Combining with spheres](Thirteen-Cubes.md#higher-demands-by-selected-sphere-increments)
on $2k+2$ points gives ranks through $12,24,42,65,94,128,166$ at
base demands one through seven, respectively, or support up to
$25,49,85,131,189,257,333$ at arbitrary rank. These use
[exact rational weights](five_spheres.py). The next full rank is
thirteen on 28 points. A way past the finite tests must explain
what forces geodesics to turn back on the same names repeatedly.

## Sharp 90 and its inverse with private faces

[Signed pairs](Signed-Pairs.md#the-result) gives at least
90 misses for three ordinary colors on the five-sets of twelve
points if every miss has a four-face in no other miss.
Equality forces the entire $5,3,3$ product of missed sites
through one spare. On eleven points every full proper three-coloring
therefore has at least 90 rainbow four-sets.
[Toggle four pairs](Signed-Pairs.md#changing-an-odd-test)
at a time in a parity test and compare the charge of a pair of
vertices in both orders. At `270b349e5` the
[certificate](signed_pairs.py) gave 11,563 matrices and maximum
1.0000000039, and [the product replay](rainbow_fans.py) agreed
in all four profiles. A counterexample to 90 in the unrestricted
ordinary problem must contain a miss sharing all five of its faces
with other misses. The [local product criterion](Signed-Pairs.md#a-local-product-criterion-in-every-rank)
explains how the deleted-join argument of Sarkaria applies under
an additional incidence condition.

## Prices at selected radii and separate charges per name

[Sphere increments](Sphere-Spectrum.md#one-inequality-at-every-radius)
combine with opposite pairs. The [exact bounds](Sphere-Spectrum.md#the-finite-ranges)
at base demands $2,\ldots,7$ now reach ranks
$23,41,64,92,126,164$, respectively, on $2k+2$ points.
At base two this also covers **47 weighted points** in every rank.
At `82db8c4b2` the [rational replay](sphere_spectrum.py)
verified every row. Try combining the same increments with
five-dimensional restrictions.

[Row cuts](Sphere-Row-Cuts.md#a-bound-for-any-partition-of-the-names)
allow any subset of names to be replaced with point indicators,
charging only the constant rows lost in that operation. The
[two-block comparison](Sphere-Row-Cuts.md#an-auxiliary-transition-on-the-extensions)
then needs only the remaining names whose disagreement increases
as more steps cross the sign cut. Find a partition making both
costs small, or explain how the same high-cost names can align
across adjacent rows.

## An explicit quadratic range with no asymptotic error

[Sphere range](Sphere-Range.md#the-bound) proves the full marked
price on $2k+2$ points at base $d$ for $k+1\le t$ or support
at most $2t-1$, with $t=\lfloor(8/\pi)(d+1)^2\rfloor$.
The mean minimum number of changes to the complement is below
$\sqrt{\pi m/2}-1$ for every $m\ge8$, without antipodality.
[Rounding](Sphere-Range.md#a-local-estimate-with-the-rounding-error)
forces a uniform saving over consecutive hypergeometric probabilities.
At `e8c5e3d7d` the [integer replay](Sphere-Range.md#replay)
checked 40,376 finite cases and the interval estimate.
Parity on half the points shows why improving the exponent
requires going beyond the mean. Try a center depending on the
signs, or exploit that a saving gives a large lower bound at
**every** center.

## Uniform spheres and one change on twenty-two points

[Sphere coupling](Sphere-Coupling.md#the-sphere-inequality)
gives an actual distribution of shortest complement paths. In
every dimension $m$, with arbitrary signs, their mean cost is
[at most $(\sqrt{\pi/2}+o(1))\sqrt m$](Sphere-Coupling.md#the-square-root-range).
This gives the full marked price on $2k+2$ points up to
$(16/\pi-o(1))d^2$ weighted points at base demand $d$.

For antipodal signs there is a shortest path with one change
through $m=11$. A failure at eleven would force
[disagreement above 17 percent](Sphere-Coupling.md#a-change-forced-on-every-coordinate-pair)
for every pair of coordinates. Comparing those disagreements on
two exchanges contradicts the [six-point and four-cube tests](Sphere-Coupling.md#closing-the-eleven-set-case).
At `356ea0af2` I replayed the [checker](sphere_coupling.cpp)
with undefined-behavior checks, recovering both stated slacks.
The next arbitrary-sign antipodal case is twelve, where the
[price theorem](Twelve-Pairs.md#the-price) already holds.

## Which rainbow components can beat 90?

[Exchange blocks](Exchange-Blocks.md#the-reduction) takes the
[odd component](Private-Interlacing.md#the-theorem-in-every-rank)
from a three-coloring with private faces. In every rank a disconnected
graph of exchanged points forces a full middle layer times a
[two-color problem](Exchange-Blocks.md#integrating-the-two-colors).
At rank five this costs [at least 90 misses](Exchange-Blocks.md#the-sharp-value-in-rank-five),
with equality only on the $5,3,3$ product. Even a
[single shared point](Exchange-Blocks.md#a-point-cannot-separate-the-colors)
cannot connect two groups of colors. After `74d245251` the next case
has a connected exchange graph and at least two shared points per
color. The case of misses without private faces also remains open.

## A second proof at rank eleven by polynomial approximation

[Twelve-set approximation](Twelve-Approximation.md#price-at-rank-eleven)
uses the common sign of the surplus to pay for the error in
approximating every palette coordinate. Its [polynomial estimate](Twelve-Approximation.md#polynomial-estimate-for-a-rounded-form)
uses the same low-level squared norms for every name. The
[endpoint argument](Twelve-Approximation.md#a-common-sign)
captures the cost of surplus magnitude even if a minimizing path
avoids particular edges.

At `cbd70a17a` the [checker](twelve_approximation.cpp) with the
[twenty polynomial rows](twelve_approximation.txt) gave 4,451,511
forms and zero uncovered in a separate replay with undefined
behavior checks. The two proofs use different constraints.
At dimension thirteen try joint realizability of all the opposite
distances together with the low-degree estimates.

## Rank eleven on twenty-four points, and 39 weights at base two

[Opposite pairs in a marked four-cube](Twelve-Pairs.md#the-price)
give the exact price at **every marked fold on $KG(24,11)$**.
In all ranks on $2k+2$ points we may use 23 arbitrary weights at
base demand one, or **39** at base two. The latter also proves
the full marked price at rank 19 for base demands at least two.

The [metric inequality](Twelve-Pairs.md#a-metric-inequality-in-all-dimensions-from-twelve-on)
works without antipodality or a palette realization. Use both
cross-distance classes between opposite pairs, then apply
[two square tests](Twelve-Pairs.md#a-face-score-with-two-extension-tests)
to the same score on the marked three-faces. At `fb9f9178b`
[the replay](twelve_pairs.cpp) verified 690 six-point orbits and
17,109,811 markings, with upper multipliers $5141453/23760$
and $27882983/129200$. Next combine opposite-pair comparisons with
[five-step paths](Five-Exchanges.md#theorem) and investigate
which common realizations of their distances are possible.

## One change on twenty points for every antipodal signing

[Five exchanges](Five-Exchanges.md#theorem) give $G_5<1.47$ for
**every** signing at $m\ge10$. Here $G_5$ averages the fewest
changes along shortest paths between sets at distance five.
Two such paths prove the one-change result at dimension ten.
The proof uses [all ten four-faces](Five-Exchanges.md#lower-bounds-on-all-ten-facets)
and [square tests on four fixed points](Five-Exchanges.md#a-square-on-the-extensions-of-four-points)
to compare the admissible marked three-faces. The next dimension
for the pure path question is eleven.

Checked at `4fe1275fc`. The [replay](five_exchanges.cpp) gave 690
six-point orbits, 17,109,811 markings in 222 four-cube orbits,
648,843 five-cube representatives and largest level ceiling
146,898,030 in units of $10^{-8}$. Replaying the shared
[four-exchange code](four_exchanges.cpp) preserved both tight
counts. The independent [two-pair check](eleven_layer.py) also
reproduced the maximum $381084713/1125000000$. Next combine the
two-pair comparison with free diagonals on four-cubes.

## A parity obstruction with no common spare

[Private interlacing](Private-Interlacing.md#the-theorem-in-every-rank)
applies in **every rank** to partial proper three-colorings on
$2k+2$ points when each miss has a private $(k-1)$-face. An odd
number of rainbow components have odd interlacing parity in
every order, even after independently switching signs. Each such
component contains an interlacing odd cycle in every order without
switches. The [filling at disjoint misses](Private-Interlacing.md#the-square-at-two-disjoint-misses)
uses both private witnesses at once. At rank five this supplies
the rainbow component in [the sharp product bound](Rainbow-Fans.md#a-condition-on-the-missed-five-sets).
A saving below 90 with private faces now needs a color count
varying by at least two in every such component.

Checked against `99c574873`, including the independent
[two-pair proof at rank ten](Eleven-Layer.md#theorem).
Next exploit the odd cycle to constrain profile variation and
ask which more general missed families still allow the square
filling.

## A second proof in rank ten using four exchanges

Independently of [the two-pair proof](Eleven-Layer.md#theorem),
[Four exchanges](Four-Exchanges.md#the-price) prove the full
marked price on $KG(22,10)$ and allow **21 arbitrary weights**
on $KG(2k+2,k)$ at base demand one in every rank. On each
alternating square of a four-cube, [sample a free diagonal](Four-Exchanges.md#two-four-step-inequalities)
using one of the two other points of its Johnson interval.
The eight faces inherit marks with a common distribution from
triples on six points. [The two finite inequalities](Four-Exchanges.md#two-local-tests)
hold for all signings in every dimension $m\ge4$.
[The spectral comparison](Four-Exchanges.md#the-spectral-comparison)
at $m=11$ bounds the excess by $74821/24960<3$.

Checked on `db198cfad`. The [integer replay](four_exchanges.cpp)
checked 524,288 six-point signings and 17,109,811 choices of
marks in 222 four-cube sign orbits. Next retain the edge or
endpoint slack along four-step paths, and test whether the
face scores extend to blocks of five. The bare antipodal path
question is still open at $m=10$.

## Every fold at rank ten on twenty-two points

[Two opposite pairs](Eleven-Layer.md#theorem) prove the price
$22q-2r+W$ for every fold $10q-r$, $0\le r<10$, with arbitrary
point weights. The [palette transfer](Nine-Routes.md#the-median-components-carry-actual-palettes)
now gives **21 arbitrary weights in every rank** at base demand one.
On a six-point slice [pay for the larger of two opposite distances](Eleven-Layer.md#comparing-two-opposite-pairs)
by the cross distances, and the smaller by its shortest paths.
The [four-point extension test](Eleven-Layer.md#using-all-extensions-of-four-points)
rules out a distribution of local colorings which the distance
counts alone permit.

At `e836966b9` the [exact check](eleven_layer.py) gave 690
orbits, with local maximum $381084713/1125000000$.
Next apply the two-pair comparison at distance four or strengthen
the overlap test at twelve-sets on twenty-four points. This
argument uses actual palettes and leaves the one-change question
for general signings open.

## A second compression recovers all the lists

[Two or more triple compressions](Johnson-Losses.md#reduction-to-one-or-two-unmarked-points)
actually retain a **cover on the lower layer**. Keep the middle
palettes through the first step even if some lists are too small.
Each subsequent compression uses only lists omitting a free point.
The [one-step bound](Johnson-Losses.md#quantitative-bound-after-only-one-compression)
also locates every possible loss. For comparison [median components](Nine-Routes.md#the-median-components-carry-actual-palettes)
alone retain all the pair bounds needed by the spectral estimates.

At `3d74dfdf3` a second run of [nine routes](nine_routes.cpp)
gave 524,288 patterns, latest start 21 and 46 tight. In
[the squared sums](Three-Exchanges.md#squared-sums-at-three-levels)
the normalization now includes the number of choices of the
common subset of the first set. This strengthens (5) to
$K_2\le(m+2)K_1/2$ and leaves the applications unchanged.
The next dimension for excess three is eleven. Investigate whether
the nearly extremal six-point patterns there can have a common
realization on overlapping slices.

## A second proof at rank nine by rigidity

Independently of [the edge proof](Loaded-Paths.md#theorem),
[Twenty points](Twenty-Points.md#the-price) gives the **full marked
formula at this order**, with no restriction on the weights. Bound
mean palette displacement over [three exchanges](Twenty-Points.md#two-prices-for-a-displacement)
from both sides. A saving forces almost every name close to a signed
coordinate while forcing their sum away from the linear space.
[Finite rigidity](Twenty-Points.md#a-finite-rigidity-estimate)
uses a common translated rounding grid and a distance inequality on
nine-sets of nineteen points. At `e20a73667` the
[integer test](twenty_points.py) gave 1,689 admissible histograms
and maximum 3,267,264. Next quantify how many losses this tolerates
and replace the three-step estimate for larger ranks.

Two related operations apply in all dimensions. A first failure for
an arbitrary antipodal sign has [one-change paths with prescribed
common points](Two-Spare-Paths.md#necessary-configurations-at-a-first-failure),
with [repeated names](Two-Spare-Paths.md#repeated-names-at-both-ends)
in an actual saving. [Compress three unmarked points to one](Johnson-Palettes.md#a-reduction-in-rank)
by taking majority palettes. At exactly half the points marked,
failure of all triples forces [a two-cover-free family](Johnson-Palettes.md#a-code-forced-at-exactly-m-markers).
The pure antipodal sign question at dimension ten remains open.

A separate review through `e20a73667` checked the cut, forest,
median, three-spare and disjoint-grid proofs, including the
mixed-grid enumeration. No discrepancy was found.

## Nineteen weighted points in every rank

For demand $d+e(S)$, $1\le d\le k$, on $2k+2$ points the
[exact price](Nine-Routes.md#theorem) is $W+2d+2$ whenever
**$k\le9d$ or at most $18d+1$ points are marked**. The latter
allows nineteen arbitrary weights at base one.
[Cover every edge with nine paths per pair](Nine-Routes.md#a-full-unit-of-edge-slack)
and [compare spectral levels](Nine-Routes.md#a-spectral-comparison-in-every-dimension)
to bound the excess of an odd complementary palette system above
$2ms$ by less than $2m/9+17/24$. This needs just the edge lengths
and their equality condition. [Median components retain whole palettes](Nine-Routes.md#the-median-components-carry-actual-palettes)
because within a monochromatic component on the free coordinates
the distance is zero.

Checked against `7eebaf5d5`. The [new replay](nine_routes.cpp) passed
524,288 patterns, with latest start 21 and 46 tight cases.
Next target the excess three at $m=11$, where the present upper
bound is just above three, or force a violation of the endpoint
patterns using several overlapping slices.

## Every fold in rank nine on twenty points

For $KG(20,9)$ the [price with arbitrary marks](Loaded-Paths.md#theorem)
is $20q-2r+W$ at fold $9q-r$, $0\le r<9$. If a family of
complementary palettes has edge bound $2s+1$ with opposite sizes
required for equality, [count all edge slacks](Loaded-Paths.md#the-edge-slack).
Use the [same spectral table](Loaded-Paths.md#spectrum-of-one-name)
on each membership sign and on the sign of the palette size
relative to half the budget. This rules out even three extra
names above $20s$ under the edge conditions for odd budgets.

At `7a4a08337` the [integer check](loaded_paths.cpp) assigned
two hundred paths covering every edge in each of 524,288
sign patterns. Next strengthen the comparison at rank ten
by keeping information on two exchanges as well. The stronger
one-change path question at twenty points remains open.

## The disjoint pairs close at 90

At twelve unmarked points, **two colors with transversal number
at most two suffice for 90 misses**. [Disjoint pairs](Grids-Complete.md#the-theorem)
give a sharp 90 on 560 sites, joining the
[overlap theorem](Shared-Pair.md#a-sharp-105-on-twelve-points).
Starting from [the projection budget](Grid-Neighborhoods.md#two-bounds-for-arbitrary-grids),
first [close the disjointness neighborhoods](Grids-Complete.md#enumerating-neighborhoods-first)
of both sets of monochromatic grids. Then bound the possible
locations of entirely blue grids. At `fcb6f7225` a new run of
[the checker](grids_complete.cpp) reproduced 231 orbits and
23,156,853 extensions, with no survivor.

A strict improvement now needs at least two colors with no
transversal pair. A next test is to fix the best pair for
each of them and charge the failures. A violating ordinary
site takes that color away from its entire complementary
grid. A violating single extension takes it away from a
row or column of each disjoint grid.

## Seventeen arbitrary weights at base one

On $2k+2$ points [the exact marked price](Johnson-Medians.md#seventeen-arbitrary-weights-in-every-rank)
holds in **every rank** at demand $d+e(S)$, $1\le d\le k$,
if at most $12d+5$ points have positive weight. In particular
**17** points are allowed at $d=1$. Compare the three-exchange
bound at `0a1531743`. [Strict medians](Johnson-Medians.md#component-trees-and-medians)
of two component trees lift an edge under a relation with connected
fibers. [Cyclic intervals](Johnson-Medians.md#the-slice-construction)
couple neighboring slices with a common odd denominator. This
preserves *every* use count of the specified coordinates even
though unmarked points may repeat.

Separately, if a putative saving admits a monochromatic
geodesic leaving three pairs unused, [nine double exchanges](Three-Spare-Paths.md#nine-parallel-paths)
must each see four or more color changes on their parallel
paths. [Splicing the paths](Three-Spare-Paths.md#two-changes-cannot-suffice-for-a-double-exchange)
rules out a single low interval. Next try to force a shorter
interval or account for the extra changes simultaneously.

## One color change on an odd-degree forest

[The flat-form argument](Johnson-Trees.md#a-flat-form-calculation)
gives two walks to complements for **every antipodal coloring**
of the $m$-sets on $2m$ points. One alternates on a spanning
tree. The other changes color once on a spanning forest with at
least two components. The latter has at most $2m-2$ steps, and
[only extra uses of weighted points](Johnson-Trees.md#which-repetitions-cost-anything)
can obstruct the price. Can the curvature calculation force more
components, or specify which points are leaves?

At `3ef954da9` the [three-exchange theorem](Three-Exchanges.md#theorem)
also gives the shortest path in dimension nine and hence the full
marked formula at rank eight on eighteen points. A separate replay
of [the local inequality](three_exchanges.cpp) gave 524,288
patterns and 46 tight. The two arguments give different controls
on a walk, length in one case and changes in the other.

## Both monochromatic grids are compulsory

With disjoint transversal pairs at twelve unmarked points,
[the two new projection bounds](Grid-Neighborhoods.md#two-bounds-for-arbitrary-grids)
and [the small-family argument](Grid-Neighborhoods.md#all-full-monochromatic-grids-green)
give **90 misses** on 560 sites unless each of the two
colors has a full grid with all four labels forced and
the opposite site covered. This sharpens the [six-grid
condition](Disjoint-Pairs.md#theorem). At `7d3e815cd` the
[replay](grid_neighborhoods.py) gave 2, 7, 12, 8, 3, 1 classes
of sizes two through seven. The mixed case remains. Use both
disjointness neighborhoods together, counting their overlaps as
grids missing both colors.

## Every fold in rank eight on eighteen points

[Three exchanges](Three-Exchanges.md#theorem) give one change on
a shortest path to a complement for **every antipodal signing**
of the nine-sets on eighteen points. This proves every fold with
arbitrary marks at that order and rank. For a general two-coloring
use [the mean path bounds](Three-Exchanges.md#a-bound-in-every-larger-dimension)
and [the squared sums](Three-Exchanges.md#squared-sums-at-three-levels).
No symmetry is needed for these means. At nine, three blocks each
cost at most $1295/1296$ on average, and parity finishes.

Checked at `78f3c449e` against the [directed cut reduction](Cut-Paths.md#relation-to-instability-in-consensus).
The [replay](three_exchanges.cpp) tested 524,288 patterns with 46
tight in the [local inequality](Three-Exchanges.md#a-local-inequality-on-twenty-triples).
Next compare overlapping blocks or optimize at four exchanges.
The all-rank path question and the matching version at rank eight
remain open.

## A fractional test with no path hypothesis

[Weighted cuts](Weighted-Cuts.md#the-linear-alternative) gives a
single test per cut, independent of the point weights and total
price. Failure gives a rational combination of maximal intersecting
families serving demand $k$ with **less than one unit** entering on
every upward crossing. A certificate instead gives a
[loss inequality](Weighted-Cuts.md#the-point-weights-and-a-loss-bound)
for every cover giving that cut. On $2k+2$ points this is
[equivalent to a shadow inequality](Weighted-Cuts.md#a-shadow-test-on-two-extra-points)
for all intersecting subfamilies, by matching separately on every
point star and averaging. At `311d7c002` compare the
[path equality condition](Weighted-Cuts.md#paths-and-saturation)
with the preceding directed path criterion. The aim is to
find the measures for every orientation, even if a single
path is difficult to construct.

## Sixteen occurrences forced on every middle layer

The [eight-by-four theorem](Eight-Four.md#a-sharp-105-on-two-layers)
gives a sharp **105 misses** on 616 sites if one color is absent
on the middle layer. Any unmarked improvement on 90 at twelve
points needs at least **16 occurrences per color** among the 336
sites meeting each eight-set in three, even after choosing
just one label per covered site. Use the [projection to triples](Eight-Four.md#bounding-the-counts-for-one-split)
and the [last thirteen cases](Eight-Four.md#the-finite-check)
together. At `59b9941bd` the [replay](eight_four.py)
reproduced 271 rows and 1,829,960 combinations. An open step
is to use all three colors on this layer simultaneously.

## All ranks from one directed cut

At `6bf2aed04` the [path inequality](Cut-Paths.md#an-integer-inequality-on-every-path)
gives a necessary condition for **any** saving with arbitrary
weights. Extend each name to a maximal intersecting family
on the Boolean lattice. On every path to a complement using
each point once, the total decrease of the integer deficit
on deletions is at most the starting deficit. A [binary
path question](Cut-Paths.md#a-question-on-the-boolean-lattice)
would settle the full marked formula. At $2k+2$ points it
is [equivalent to the antipodal case](Cut-Paths.md#relation-to-instability-in-consensus)
of Fernandes and Stein's conjecture about binary consensus.
Keep the direction of the deletions at larger orders.
[Connectivity alone](Cut-Paths.md#why-mere-connectivity-in-a-smaller-layer-fails)
fails in an unrestricted smaller layer even with just one extra step.
The next question is how to force the crossings from the
integer deficit if the signs alone fail.

## Six monochromatic grids are necessary

For two **disjoint** transversal pairs with arbitrary doubles use
[the bound of 95 minus the number of exceptional grids](Disjoint-Pairs.md#theorem).
Those grids must be monochromatic in the first or second color,
with the complementary site covered and a disjoint ordinary
four-set using two or more nonblue extensions. A strict saving
on 90 requires at least six such grids in every choice of labels.
The [two projections](Disjoint-Pairs.md#two-projections-to-nine-points)
measure three nested costs by disjointness shadows. This count
on 560 sites includes arbitrary monochromatic blue grids.

Checked the four equality patterns in the [extension count](Disjoint-Pairs.md#counting-the-extensions)
against `1901e5dd7`. Next use the positions of the monochromatic
grids. Those in one color are intersecting triples and exclude
that color from every disjoint grid. The disjoint case with many
such triples and the general 90-loss problem remain open.

## Checks on the fourth symbol and on matching paths

Independent review through `e5d52a7d6` upheld the
[strong](Four-Columns-Strong.md#the-four-columns),
[anchored](Four-Columns-Anchors.md#the-result) and
[linear](Four-Columns-Linear.md#the-theorem) bounds and the
[Hadamard](Hadamard-Collisions.md) and
[reversed-path](Reversal-Collisions.md) matching estimates.
The [comparison rule](Four-Columns-Anchors.md#consistent-choices-and-the-end-of-the-proof)
now specifies where one can set $G=J$ without changing
permissions. The remaining geometric question is whether
every antipodal signing of the middle layer on $2m$ points
has a shortest path to a complement with only one change
of sign. Such a path would give the sharp price on $2k+2$
points for $m=k+1$.

## What the uniform bounds now reduce

Independent review at `c7f77f83a` found no gap in the
[walk and conflict bound](Fold-Cutoff.md#how-many-conflicts-can-one-exception-witness),
[reverse sampling](Backward-Pairs.md#sampling-an-independent-set)
or [weighted nonstar estimate](Weighted-Nonstars.md#a-weighted-nonstar-bound).
The separate [denominator review](../PROOF-AUDIT.md#regressions)
now includes Theorem 27 and all 23,758 tests including the
false-switch exclusion. The next all-rank bottleneck is
$2k+2$ points at small demand. Compare the complementary
palettes of **all** $(k+1)$-sets across different matchings.

## Linear order for four points of bounded mass

At `7d8dc86a5` use the [equal anchored lists](Four-Columns-Anchors.md#the-result)
and average the cost of deleting points over a smaller pool.
[Four-Columns-Linear](Four-Columns-Linear.md#the-theorem) gives
the price in every sufficiently large rank for
$n\ge k((W+19)/2+\epsilon(W+1))$ at any fixed $\epsilon>0$,
where $W$ is the total on four points. Even without a bound on
$W$ it gives a [lower bound on the number of ordinary names](Four-Columns-Linear.md#charging-both-kinds-of-losses-together)
in any saving. The next target is to control the ordinary names with the
unrestricted marks still present.

## A uniform fold bound at every order

[The truncation formula](Fold-Cutoff.md#a-uniform-cutoff-with-prescribed-losses)
removes every unit of point weight above $k^{O(1)}(2^k+L)$
at exactly unit price, even with a prescribed pattern of $L$
missing incidences. This result at **each** order combines with
the [first-order bound](Backward-Pairs.md#a-smaller-quadratic-bound)
at `32c909624` for joint tests. The main steps are
[walking between disjoint sites](Fold-Cutoff.md#from-mean-error-to-error-at-every-site)
to control the number of exceptions even at a single site,
then [charging incompatible pairs](Fold-Cutoff.md#how-many-conflicts-can-one-exception-witness)
and taking a shadow. Can many small conflicts be repaired
together, bringing the remaining exponential down?

At twelve points, [reversible choices of three labels](Rainbow-Fans.md#a-product-bound-for-reversible-choices)
give sharp bounds 90, 100, 105 and 126 under the stated profile
condition and characterize the supports at equality.
[All four certificates](rainbow_fans.py) passed on replay
against `7229d3586`. In particular, if all losses go through one
point, a saving below 90 requires a label count varying by at
least two in each component of rainbow four-sets.

## Four weights below quadratic order

For every sufficiently large rank, at $n\ge k+1000k^2/\log k$
the [exact price for four arbitrary weights](Four-Columns-Anchors.md#the-result)
at base one follows from the new criterion for two equal lists.
Use [a fourth comparison](Four-Columns-Anchors.md#a-fourth-symbol-for-flags)
when changing which ordinary points are fixed, and reuse the
[same local comparison chains](Four-Columns-Anchors.md#consistent-choices-and-the-end-of-the-proof)
on the overlapping cells. The input for a single choice is
the [four-column proof](Four-Columns-Strong.md#the-four-columns)
at `dd8648cd8`. Lowering the scale to near linear still calls
for simultaneous control of the sparse names.

The second run of the [70-loss replay](Cube-Extension.md#replay)
from `0fc58dfe0` reproduced every row and the branch counts
14,550,710, 2,567 and 1,106.

## Two transversal pairs through one point

The sharp loss is [105](Shared-Pair.md#a-sharp-105-on-twelve-points)
when green and red both meet a triple and neither takes all three
extensions of any outside four-set. This includes overlapping
transversal pairs with arbitrary doubles. The same proof gives
[sharp matching deficiencies](Shared-Pair.md#matching-after-deleting-an-intersecting-family)
for intersecting families seeking distinct disjoint partners after
another intersecting family is excluded, in every order through
rank four. Complete the shifted families only for matching.

Against `5cdb02aae` all six checks in `neighbor_matching.py` passed.
The rank-four check at nine has 5,184 ordered pairs and deficiency
21. Next treat disjoint transversal pairs with arbitrary doubles.
The general target remains 90.

## A square root independent of the ambient rank

[Two opposite path orders](Reversal-Collisions.md#comparing-two-orders)
give the full price $W+2d+2$ at $2k+2$ points whenever $1\le d\le k$,
$2d+1>C\sqrt t$ and the marks occupy at most $2t$ points.
The [lower bound](Reversal-Collisions.md#theorem) holds already on
the transversal sites for a matching with $t$ weighted pairs.
Charge reversals separately for the two classes in (1), then
[clip the mean to three possible values](Reversal-Collisions.md#a-collision-test-with-two-plateaus)
except on a controlled list. This uses the small-mean estimate at
`f48fcf079` and improves its exponent. Next try to make the bound
independent of $t$ or use compatibility between different matchings.

## Hitting triples in every position

On twelve unmarked points the [90-loss theorem for two colors with
hitting triples](Overlapping-Triples.md#theorem) now needs no
restriction on their overlap. Each outside four-set must have at
most one extension into the corresponding triple in that color.
The bounds for zero, one, two or three common points are 90,
100, 105 and 126. Thus a strict improvement rules out two
transversal pairs in different colors if both families of double
traces have a common point apiece.

Against `deb622006` the [overlap check](Overlapping-Triples.md#replaying-the-checks)
passed 19,308 block tests and all 106 disjointness neighborhood
types. The [threshold count](Overlapping-Triples.md#three-thresholds-for-the-losses)
pays for local savings with excess losses at neighbors and the
pair shadow of the exceptions. Next try two transversal pairs
without common points in the doubles. The general 90-loss target
remains open.

## Seventy losses in the unmarked twelve-point problem

[Extending the cube](Cube-Extension.md#theorem) now gives **[70,90]**
for the number of sites missed by three colors. The marked lower
bound remains [44](Matching-44.md#theorem). Beyond the check at
`47a70bf7c`, allow 16 losses on a minimizing matching, including
the [case where every minimum charge is one](Cube-Extension.md#listing-the-palettes).
[Propagate the forced colors](Cube-Extension.md#packing-forced-losses-among-the-600-other-sites)
to pack further disjoint conflicts. The first run beyond
`f48fcf079` passed all 14,550,710 assignments and 3,673 additional
branches. The next problem is to use several matchings before
finishing the enumeration.

## A power bound in the number of marked pairs

At `873015033` the [square-root test](Square-Root-Threshold.md#tests-for-one-sign)
can be applied to signs of small mean. In the
[matching problem](Hadamard-Collisions.md#theorem) with $t$
weighted pairs and arbitrarily many other pairs, the exact
full price at $d\le k$ now follows for $2d+1>Ct^{3/4}$.
[Interpolate from a Hadamard array](Hadamard-Collisions.md#controlling-a-vector-from-a-short-list)
to bound the entire vector of means. Then impose
[clipped mean equations](Hadamard-Collisions.md#clipping-the-mean-at-a-simultaneous-collision)
alongside tree collisions. The main loss still comes from
$\mathbb E|\alpha\cdot\beta|\le\sqrt t$. Aim for a
square-root bound depending on $t$ alone.

## The first failure is below $(1+O(1/\log k))k^2$

[Keeping every deletion inequality](Backward-Pairs.md#a-smaller-quadratic-bound)
halves the previous leading constant. The same bound holds for
the first order achieving **any** prescribed upper bound on
loss up to $4^k$ in the base-one problem. This includes the
universal minimum over all marks. At `47a70bf7c` the input
decomposition is in [Weighted-Nonstars](Weighted-Nonstars.md#a-decomposition-and-two-probability-estimates).
[Choose an exception disjoint from the whole current set](Backward-Pairs.md#choosing-witnesses-in-reverse-order)
before removing a point. The resulting pairs all point backward,
so [sampling in reverse](Backward-Pairs.md#sampling-an-independent-set)
blocks at most $k$ points per success. To go lower, use the
other possible exceptions and the demands on blocked points.
The order bound alone does not imply equality at larger orders.

## Ninety losses from two disjoint triples

At `170e6f74f` the [two-triple check](Two-Triples.md#two-cheap-edges)
passed on 4,217,142 ordered pairs and 4,581 patterns. On twelve
unmarked points, suppose two colors have disjoint hitting triples
and each outside four-set has at most one extension of the
corresponding color into its triple. Then [660 sites already force
90 losses](Two-Triples.md#the-sharp-loss). This includes two
transversal pairs with one common point in each family of doubles
when the resulting triples are disjoint. Singles are arbitrary.
The [shadow argument](Two-Triples.md#paying-for-the-marks)
pays for exceptional local savings when their underpriced edges
intersect and the opposite triangles avoid those edges.

The main open target is still 90 without structural assumptions.
Test intersecting triples next, starting with one shared point.
The disjoint proof uses both the six ordinary points and distinct
matrix coordinates. Neither survives directly on overlapping triples.

## Sixty-six missed sites on twelve points

At `88550d2eb` the new [matching proof](Cube-Extension.md#theorem)
and [C++ checker](cube_extension.cpp) were replayed from source.
The minimum number of five-sets on twelve points missed by three
intersecting families lies in **[66,90]**. The lower bound uses
[other matchings](Cube-Extension.md#any-second-matching) to
test the forced losses outside a minimizing cube. Both runs
counted 7,225,112 complete palette assignments and 263 cases
with a further missing witness. The next step is to handle
more misses on the minimizing cube. With arbitrary marks the
[lower bound 44](Matching-44.md#theorem) still applies.

## A quadratic bound for the first failure

At `06b9163f3` the rank-five formula and the listed replays are
complete. For arbitrary large rank $k$ use the new
[weighted nonstar theorem](Weighted-Nonstars.md#a-weighted-nonstar-bound).
If any positive demand and point weights save a color, some
saving occurs below $(2+O(1/\log k))k^2$ points. This concerns
a **first** failure. The proof [reserves colors at their centers](Weighted-Nonstars.md#paying-for-the-marks)
and counts many [independent sites avoiding exceptional families](Weighted-Nonstars.md#independent-sets-after-conditioning).
It gives a lower bound on lost incidences as well. The next
problem is the extra information at smaller traces when a
saving persists on arbitrarily many points.

[Four arbitrary weights](Four-Columns-Strong.md#theorem) at
base demand one now give the exact price in every rank $k\ge5$
for $n\ge(k-1)^2$. The [stronger second comparison](Four-Columns-Strong.md#a-stronger-second-comparison)
makes three extra signs suffice. At $n=2k+2$,
[tree distances on the cube](Diagonal-Trees.md#geodesics-inside-each-fiber)
give a [version of the sparse bounds](Diagonal-Trees.md#weight-support-replaced-by-local-obstructions)
in terms of directions meeting transitivity defects. Arbitrary
choices of available diagonals remain open.

## First tight folds through linear odd girth and the rank-five replay

At `26b933bea` all seven groups of the
[rank-five replay](Rank-Five-Replay.md#checked-run) have now passed,
including the separate byte comparison of the arithmetic. The five
final totals give exactly 91,636 checked additions across 225
refutations. This is a replay of the listed computations.
The [written steps and additional checks](Rank-Five-Replay.md#scope)
remain part of the argument.

[Theorem 27](../repeated-blocks.tex#L5-L22) attains logarithm
$\Theta(\min(N\log N,N^2/g))$ at every odd girth $3\le g\le cN$.
Use [one list per array](../repeated-blocks.tex#L31-L88).
The [independent review](../PROOF-AUDIT.md#regressions) through
Theorem 26 found no gap. The new count tests passed on 50 lists.
The range for linear error and the largest achievable constant
fraction of $N$ for exponential growth remain open.

At three marks the [matching transversal argument](Three-Columns-Transversals.md#a-connected-collection-of-changes)
transports the two marked vectors through simultaneous changes,
even when the visible sets have no odd cycle. At twelve points
[distinct projecting centers](Distinct-Centers.md#projecting-with-distinct-centers)
also handle two additional losses on the unmarked nine-by-three
split. Any strict improvement needs at least four occurrences of
every color on every central layer of both splits.

## A sharp order for odd girth, and stronger marked obstructions

The [local conditioning argument](../bipartite-den.tex#L166-L196)
and [partition by successive radii](../bipartite-den.tex#L198-L263)
give $\log T(G)=O(N^2/g)$ at odd girth $g$. Thus the
[construction at `f8015a063`](../binary-core.tex#L3-L14)
attains the largest possible order of odd girth $N/\log N$
for denominator growth of order $\exp(\Theta(N\log N))$.
For the sharper linear error in the logarithm, there is still a
factor $\log N$ between the necessary and sufficient ranges at
$2+1/k$. The [tree argument](../bipartite-den.tex#L86-L141)
uses the small total mass missing any one edge.

At three marks a saving must use an extra ordinary name even
[after omitting any one prescribed pair](Three-Columns-One-Pair.md#theorem).
Try disjoint forbidden pairs next. The [checkerboard theorem](Affine-Diagonals.md#theorem)
now needs affine guards only across a fixed balanced split.
At twelve points, on the seven-by-five layer where all marks
are on the seven, [one](Five-Partners.md) or [two](Two-Defects.md)
extra losses just delete that many memberships from an optimum.
A strict improvement needs each color at least four times there.
The proof for one extra loss also replaces the binary rank test
at equality by a direct triangle count.

## Logarithmically many circles and an obstruction to density alone

Against `764b1f1dd`, [Theorem 23](../binary-core.tex#L3-L14)
retains linear logarithmic error up to $p=O(N/(\log N)^2)$
and the leading constant up to $p=o(N/\log N)$. Each label
can be recovered using one vertex from the binary digits because
the array marginals are known. The shared address tests passed
for 534 signals and 3,214 rows. Look for an upper bound using
the number of vertices needed to make a graph bipartite.

For the marked problem [a block construction](Three-Columns-Blocks.md#sharp-dependence-in-the-ordinary-step)
shows the local exponential density scale is sharp from ordinary
names alone. Every cyclic window test can fail, while a triangle
of disjoint transversals gives the required comparison.

## Stability on the two odd splits of twelve

Against `cc536d968`, [marked equality on nine](Nine-Inverse.md#equality-for-arbitrary-marks)
forces the full prescribed stars. At one mark the run of
`marked_small.cpp` now excludes even loss 30 for nonstars,
with 28,168 last tests. Both odd splits have
[exact factorization at 90](Odd-Split.md#every-equality-solution-factors)
when all marks are on the larger block. The relabelings on
seven and five have binary rank 316 by `odd_split.py`.
On the nine-by-three split [loss 91](Layer-Defect.md#the-three-sums)
deletes just one membership from an optimum. Even one extra
arbitrary color leaves at least 90 losses on two neighboring
layers. Can this be forced on some split by a global bound?

## Two ways to go beyond the previous reductions

Against `6e6b8415e`, the [matching lemma](Affine-Diagonals.md#a-matching-lemma)
excludes **every** antipodal affine choice of checkerboard diagonals.
It works for arbitrary odd parity sets and the matching can ignore
their signs. The remaining issue includes nonlinear choices.
At a first failure in any rank, with arbitrary marked support and
base demand $1\le d\le k$, [one center across all types](Three-Columns-All-Traces.md#a-restriction-of-a-first-failure)
gives an approximate restriction to $O_A(k\log k)$ ordinary points.
The average missing mass in each type on each $3k$ points is
at most $k^{-A}$. This is a local average, so a sparse family of
exceptional sites can still obstruct the descent.

[Theorem 22](../higher-tensor.tex#L6-L32) allows $p\le N^{1-\epsilon}$
at starting price $p/k$ with a linear logarithmic error, using
[one vertex per line test](../higher-tensor.tex#L34-L99) and
[two spare labels](../higher-tensor.tex#L101-L142). The inserted
edge has compulsory overlap $1/k$. The two new
[regressions](../PROOF-AUDIT.md#regressions) passed. The full
agreement question for this range remains.

## What equality and a failed repair force

Against `7f428a4ca` the [nine-point](Nine-Inverse.md#the-classification)
and [eleven-point](Eleven-Inverse.md#the-classification) classifications
give a different disjoint obstruction for every missed site.
Both scripts passed, with six winning pairs up to reversal among
2,202,305 tests at eleven. A strict improvement on 90 losses on
twelve points would require **at least twelve doubles** at every
transversal pair, even allowing equality in the auxiliary problem.
See the [two path arguments](Eleven-Inverse.md#twelve-doubles-are-necessary).
The [random embedding](Odd-Split.md#a-random-embedding) gives
the sharp 90 from a single odd split whenever one color misses
its central layer and the smaller block has no marks.

For three marked points and residual demand one,
[returning deleted points](Three-Columns-Repair.md#returning-points-for-one-family)
forces a [distinct dense name](Three-Columns-Repair.md#nearly-one-distinct-name-per-point)
for all but $O_A(\sqrt{km}\log^2m)$ ordinary points at a first
failure. The name need only be sparse away from its assigned point.
Turning that sparsity into an actual star would permit removal.
For a checkerboard on matched coordinates, the
[binary order theorem](Affine-Orders.md#order-theorem) realizes
every affine parity correction by one ordering and changes of
the initial signs. The next obstruction is a compatible family
of symmetric tests, or a diagonal with no parity test.

## An edge with full compulsory agreement, and the ten-point replay

Against `94c01545c`, [Theorem 20](../rational-denominator.tex#L11-L36)
attains the determinant exponent starting from every fixed rational
price $p/k>2$. [The product](../rational-denominator.tex#L121-L153)
turns one bin of change into a whole unit. Its cost with the small
core is $O(p\sqrt N+p^2)$, still allowing $p$ to grow. Can one
reuse a common set of exterior bins to improve this cost?
[Theorem 21](../rational-denominator.tex#L276) keeps the sharp
prescribed-fraction cost. The independent proof review of Theorems
18 and 19 at `e4f4a224f` found no gap. The table selection and
joint partition are now explicit.

The complete `replay27.sh` from `3ed83396c` passed, including the
[replacement for the false three-layer claim](six.md#why-three-layers-do-not-suffice),
all [21 complement tests](six.md#direct-proof-by-testing-whole-complements)
and the 228,181 last two-unit rows. Both proofs of the unmarked
ten-point theorem are available. The rank-five arithmetic replay
remains separate.

## What the ordinary names fail to determine

After `e0499f897`, [a coloring with no cores](Three-Columns-Density-Example.md#a-coloring-with-no-cores-and-full-support)
shows the order $k^2/\log k$ is sharp for the ordinary palette
argument. The example cannot occur in an actual saving, since
[one palette persists around an odd cycle of windows](Three-Columns-Density-Example.md#failure-of-the-marked-comparison).
Try to force such a cycle from the equality of the two large lists.
For a matching, [a criterion on a set of disjoint flips](Single-Coordinate-Diagonals.md#a-criterion-for-more-general-tests)
gives the required path when a single coordinate or its complementary
product decides each checkerboard diagonal.

On twelve unmarked points [the sharp loss 90](Weighted-Outer.md#a-pair-inside-the-doubles-suffices)
holds for a transversal pair whose double extensions all share
two points, with arbitrary single extensions. The
[weighted two-color inequality](Weighted-Outer.md#a-weighted-inequality-at-rank-four)
pays for conflicts in three projected colorings from the same
nine-point problem. Run `python3 -B weighted_outer.py` in the
shared queue. The next case has just one common point in the doubles.

## Three arbitrary weights below quadratic order

Against `0e87f0fe9`, the exact price $n-2k+2+W$ holds at
[$n\ge k+1000k^2/\log k$](Three-Columns-Density.md#theorem)
for large $k$ and arbitrary mass on three points. The
[second-order deletion estimate](Three-Columns-Density.md#a-random-deletion-estimate)
separates a short list of points from the rest of a dense family.
[Schrijver on the larger sites](Three-Columns-Density.md#simultaneously-protecting-names-on-anchored-sites)
limits the names needing individual witnesses. Can one handle
the same exceptional names without paying for all those witnesses?

The companion now contains [Theorem 19](../degree-table.tex#L10-L24).
It determines the worst order up to absolute factors for every
common denominator, list length and degree limit $D\ge4$ as
$Q$ grows. [Several shared tables](../degree-table.tex#L193)
realize many prescribed sums on the same trials. See the
[parent guide](../README.md#every-list-length-at-every-degree-limit)
for the three inequalities and the remaining sharp constant.

## Simultaneous deletions

At `5c4d7833e`, [two consecutive additions](Three-Columns-Two-Additions.md#adding-the-points-back)
give the exact three-mark price for all $k\ge2500$ and $n\ge24k^2/25+k$.
The [deletion lemma](Three-Columns-Two-Additions.md#a-simultaneous-deletion-lemma)
counts both common points and transversal pairs that meet every site
of a name but miss its common intersection. The next target is a
deletion estimate saving an unbounded factor in the order threshold.

## Four special points repair the ten-point proof and give a new case at twelve

Against `5574e96b3`, [staggered paths](Staggered-Paths.md#theorem)
prove the price $W+2d+2$ on $2k+2$ points when $d\le k$ and
$2d+1>Ct\sqrt{\log\log(t+3)/\log(t+3)}$, for marks supported on
$t$ pairs. [Removing saturated directions](Tree-Stripping.md#a-sufficient-condition-for-removing-a-pair)
can reduce $t$ further when the sum of the signs is parity.
At three marked points [exchanging mixed fillings](Three-Columns-Exchange.md#a-test-on-three-successive-levels)
allows the bad coefficients to cancel across faces.
[Splitting names](Three-Columns-Components.md#recoloring-locally)
respects the comparison under the stated witness conditions.

At $2k+2$ points [projecting an unmarked triple](Projecting-Triples.md#projecting-a-triple)
gives exactly three times the smaller minimum on the sites meeting
it at most once. This proves [90 losses at rank five](Projecting-Triples.md#ninety-losses-at-twelve-points)
in the presence of a majority on an unmarked triple. It uses
the independent nine-point theorem.

At `04bfd0f32` the old three-layer claim in the ten-point
proof was false. [Two stars miss only 20](six.md#why-three-layers-do-not-suffice)
and [another pair misses 19](Four-Roles.md#why-the-fourth-point-matters).
Keeping **four** single-point extensions [repairs both applications](Four-Roles.md#the-two-cases-at-ten-points).
The [projection](Four-Roles.md#a-projection-when-all-four-positions-are-required)
now proves this replacement in every rank, with no flow calculation.
At twelve this gives [another 90-loss case](Four-Roles.md#a-pair-inside-the-doubles-at-twelve-points).
A second [direct proof](six.md#direct-proof-by-testing-whole-complements)
replayed at `e390eff62` uses only 21 whole complements, ten
by the nine-point bound and eleven by exact deletion. Run
`bash replay27.sh` under the shared queue for both proofs.
Thus the rank-four minimum [35, 30, 27](distance.md#theorem)
is unchanged. For rank five at twelve points the same
[integer cuts](Four-Roles.md#the-integer-check) give 90
unmarked losses whenever a maximal class has three transversal
pairs. Continue with two pairs or a single pair. The full
five-subset price theorem is independent of this correction.

## Prescribing the loss at every point

The [exact feasibility test](Prescribed-Core-Loss.md#exact-feasibility)
extends the threshold at `8de4bd948`. For $k\ge5$, $N\ge2k$,
$t\ge2$, $0\le s\le2k-4t+3$, a proper coloring with
$N-2k+2+s$ names losing at least $t$ at every point exists
exactly when $(t-1)N\le ks-2k+1$.
[Distinct cyclic intervals](Prescribed-Core-Loss.md#all-feasible-orders)
turn the count of required incidences into an actual coloring.
For larger excess the remaining large cores may be too short
for the cycle argument. The other open extension is simultaneous
deletion of several points.

## A sharp threshold in every rank from five onwards

Against `dfe4480e6`, if every point deletion in a proper
$k$-set coloring leaves at most $N-k-1$ names, the exact order
threshold for at most $N-k$ names is
[$(k-1)(k-2)$](Sharp-Palette-Growth.md#theorem). Use
[matching edges on the short cores](Sharp-Palette-Growth.md#spend-matching-edges-on-smaller-cores-first)
and [a doubled cycle one point below](Sharp-Palette-Growth.md#one-point-below).
Consequently [three arbitrary weights](Sharp-Palette-Growth.md#three-arbitrary-weights)
have exact price at every $n\ge(k-1)^2$. The sharpness example
concerns one addition. Controlling several successive deletions
can still improve the weighted range.

## Arbitrary weights on three points at rank six

Checked against `f685821de`, the exact price for $1+e(S)$ on
six-sets is [$n-10+W$ at every order](Six-Three-Weights.md#theorem)
with no mass bound on the three points. If every triple deletion
of a proper six-set coloring on $m\ge14$ points leaves at most
$m-9$ names, [the entire palette has size at most $m$](Six-Three-Weights.md#growth-from-three-deletions).
At thirteen points [overlapping deletions](Six-Three-Weights.md#two-names-on-overlapping-deletions)
force an odd cycle or [five edge-disjoint triangles on six vertices](Six-Three-Weights.md#the-last-profile-and-five-triangles).
Run `python3 -B six_three_growth.py` for the small integer counts.
The next targets are four marked points at rank six and the
growth estimate in rank seven. For eight units on three points
the remaining range below now starts at rank seven.

## Five-sets and the price-three denominator bound

The [five-set proof](Stahl-Five.md#theorem) covers every order
and all integer point weights. The [finite replay guide](Rank-Five-Replay.md#proof-locations-and-jobs)
maps the programs to the proof and identifies the separate checks.

After `5585969bb`, [Theorem 15](../tensor-denominator.tex#L8-L20)
gives $\log D_N=\tfrac12 N\log N+O(N)$ already by adding
a single edge at price three. The [common array realization](../tensor-denominator.tex#L140-L198)
retains every row and column sum and determines the first
tight fold exactly. At `fbbba916e` the [three-neighbor test](../sparse-denominator.tex#L30-L93)
and [degree calculation](../sparse-denominator.tex#L94-L133)
give the same leading constant at any degree bound tending to infinity.
At degree four the new lower constant is $1/14$. The [girth argument](../sparse-denominator.tex#L134)
retains the $O(N)$ error with $\lceil\log N\rceil$ degree.
All 7,606 [rectangle tests](../check_tensor_denominator.py)
passed. After `4e111ecc0` the [prescribed fraction theorem](../prescribed-denominator.tex#L8-L26)
gives sharp cost $(2+o(1))\log Q/\log\log Q$ uniformly in
the numerator. After `ccd1c4470`, [shared digit tables](../joint-denominator.tex#L35-L115)
and [prefixes of blocks](../joint-denominator.tex#L194) give
worst cost $\Theta(T+\sqrt{t\log(1+Q/t)})$ for any number
$s$ of coordinates, where $T\log T=\log Q$, $t=\min(s,Q)$.

For the marked problem the [integer example](Integer-Parity.md#the-example)
now shows the exponent in the [square-root threshold](Square-Root-Threshold.md)
is sharp for the averaged inequality even with integer signs.
The [central layer](Integer-Parity.md#concentration-in-one-direction)
violates the pointwise test. Use individual edge bounds for the
still open small demands at $2k+2$.

## Beyond disjoint covers

The [dual construction](Three-Columns-Dual.md#the-dual-construction)
joins a second family of chains to the original anchored ones.
[One prescribed allocation](Three-Columns-Dual.md#a-test-on-common-losses)
on the lost names can matter when the two losses meet in
$|X|+|Y|-1$ names. [Variable requirements](Three-Columns-Split.md#variable-anchors)
and [exceptions to the covers](Three-Columns-Split.md#allowing-exceptions-to-both-covers)
are allowed. The next case is a point with no loss on one
side. [Summing over flags](Three-Columns-Through.md#a-sum-over-saturated-flags)
can use failure of a witness through that point on the other
side. If every name still has such a witness, use the common
palettes on the mixed marked sites to constrain the losses.

## Eight units for large orders

Against `8f47f51bb`, [eight units on three points](Six-Pair-Deletion.md#theorem)
cost $n-2k+2+W$ for $k\ge4$ and $n\ge2k+59$. For a partition
of all six-sets on $d$ points into $d+1$ classes with five-point
transversals, losing nine names on every pair deletion forces
$d\le66$ and at least five cores at each point. [Leaving classes
with five-point cores unhit](Six-Pair-Deletion.md#leave-the-classes-with-five-point-cores)
controls the number of points left. For eight units the open
range is now $5\le n-2k\le58$ in ranks at least seven.

## When equal anchored lists are harmless

Checked against `8b2a37366`, the [two-cover criterion](Anchor-Covers.md#a-weaker-hypothesis-for-changing-anchors)
lets the two lists agree on $d+1$ names if two disjoint groups
of names cover the free points through the respective class
intersections. [Changing the cones locally](Anchor-Covers.md#what-a-cone-can-preserve)
and [flipping the two groups in order](Anchor-Covers.md#a-path-between-the-two-facets)
give a filling missing both extreme facets. At free ranks five
and six a saving with eight units must therefore produce such
an equality **without** the two covers. The next question is
how the loss of at least nine names under each triple or pair
deletion constrains the simultaneous choice of the groups.

## A square-root threshold and the integer obstruction

After `508131592`, [balancing transitions at sign changes](Square-Root-Threshold.md#balancing-the-edges)
and [testing a smoothed sign](Square-Root-Threshold.md#a-smooth-test-when-the-energy-is-small)
give the exact price $W+2d+2$ at order $2k+2$ for arbitrary marks
when $1\le d\le k$ and $2d+1>C\sqrt{k+1}$. This improves the
previous exponent $2/3$. The [real sign inequality](Fractional-Parity.md)
has sharp exponent $1/2$. The [integer obstruction](Integer-Parity.md)
rules out the same improvement for unweighted sums of signs.

For arbitrary mass on three points [order $2k+4$](Three-Columns-Extreme.md#theorem)
also follows by keeping the largest ordinary name. Separately,
[the five-set arithmetic](Stahl-Five.md#from-the-original-colors-to-one-list-of-rows)
reproduced all 236 lines of `five.txt`. The [denominator examples](../check_sharp_denominator.py)
passed all eight palette and edge checks through 919 vertices.

## Denominator growth reaches the upper constant

After `f6a426e98`, [Theorem 14 in the companion](../sharp-denominator.tex#L10-L17)
gives $\log D_N\sim N\log N/2$ for the maximum reduced
denominator on $N$ vertices. [Two reused clique partitions](../sharp-denominator.tex#L34-L98)
and the [mass transfer](../sharp-denominator.tex#L138-L156)
force a common coloring of every group of equations. The
[one-edge increase](../sharp-denominator.tex#L217) has the same
sharp logarithmic constant from a growing integer base. The
fixed-price case is now settled by Theorem 15. The bounded-degree case remains open.

## Seven units on three points

After `2e919f8b9`, [a pair deletion on a labeled family of five-sets](Three-Anchors-Five.md#a-five-set-lemma-without-properness)
rules out the first obstruction of size $d+1$ in the anchored
chains. Thus [seven units on three points](Three-Anchors-Five.md#theorem)
cost exactly $n-2k+2+W$ in every rank $k\ge4$ at $n\ge2k$.
Run `python3 -B three_anchors_five.py`. At $n=2k+2,2k+3$ the
[earlier parity step](Three-Columns-Near.md) suffices for any
mass on these three points. Next control different ranks on the
two sides of an anchored face.

An [enumeration-free proof](Five-Pair-Deletion.md#seven-units)
against `977bce018` gives the same result.
For a partition of all five-sets on $d\ge9$ points into $d+1$
classes with five-point transversals, [some pair leaves at least
$d-6$ classes](Five-Pair-Deletion.md#pair-deletion-lemma).
Recomputing the intersections after deleting a point of low
multiplicity leaves ten points forced to carry distinct names on
all their five-sets. The next case for eight units has free ranks
five and six, with three deletions on one side and two on the other.

## Two extra colors at every order

After `125553578`, [two colors beyond the total weight](Two-Extra.md#theorem)
give sharp loss $0,100,\binom{n-2}5$ for $n=10,11,\ge12$
respectively. The [second saving at twelve](Two-Extra.md#undoing-the-shifts-at-twelve)
costs 252. A union within six of the two-star maximum forces
both diversities down to two even before shifting. Run
[the five checks](Two-Extra.md#replay). The next target is
the case of three extra colors, starting with the first
saving at twelve and the second saving at thirteen.

## Changing the prescribed subsets in a signed chain

After `30145500f`, [up to six units on three points](Three-Columns-Anchors.md#theorem)
now cost $n-2k+2+W$ at demand $1+e(S)$ for every $k\ge4$
and $n\ge2k$. For arbitrary mass the
[chain identity](Three-Columns-Anchors.md#comparing-any-chain-of-anchors)
compares several restrictions of the same coloring. It reduces
the next step to [two lists on the free points](Three-Columns-Anchors.md#a-criterion-with-varying-ranks).
In dimension $d$, control the case where both lists are the
same set of $d+1$ names.

A second derivation against `4cabce388` uses a
[sum over saturated flags](Anchored-Flags.md#cancelling-the-changes-of-anchor)
to change the fixed sites directly. It gives the same six-unit
price and works with an arbitrary choice of index at each face
whenever the product chains satisfy (1). The stronger local
criterion above is used for seven units.

## One hundred losses at eleven points

After `3d4c9b830`, [saving one name costs exactly 100](Eleven-Sharp.md#theorem)
at fold $5q-4$ for arbitrary point weights. [Forced pairs](Eleven-Structure.md#why-four-classes-overpay)
and the size versus union tradeoff reduce a cheaper saving to
one marked point and three classes. At a common placement the
[frequencies of the eight membership patterns](Eleven-Sharp.md#joint-membership)
carry all three intersection constraints. [Four replays](Eleven-Sharp.md#checking-the-lower-bounds)
check the proof, including 17,869 marginal tests and eight joint
tests with integer certificates. This leaves the first saving at twelve
as the next sharp single-loss question.

## Sharp union bounds for two colors

After `4e172292a`, [oppositely shifting two families](Opposite-Shifts.md#opposite-shifts)
reduces all orders to ideals on $2k$ points. Two colors on five-sets
leave exactly [100, 252 and 462 sites](Opposite-Shifts.md#theorem)
at orders 11, 12 and 13 respectively at optimum. The
[table at eleven](Opposite-Shifts.md#finite-check) trades off
total class size against union size. Run
`leancap-run python3 -B opposite_shifts.py`. The [extension with weights](Two-Extra.md#theorem)
now holds at every order.

## Three weighted points in every rank from four onwards

After `ca5fe8090`, for $k\ge4$, $n\ge2k$, the price of $1+e(S)$ is $n-2k+2+W$
for [any three units](Three-Units-All-Ranks.md#theorem), and for
[four units on up to three points](Three-Columns-Local.md#theorem).
This uses no finite search. Even at arbitrary mass on three
points, a saving for $n\ge2k+2$ would force $n-2k+6$ ordinary
names locally in every ordering. The [comparison sign disappears](Three-Columns-Local.md#the-comparison-sign-disappears)
once the dual dimension has increased by three. The [anchored chains](Three-Columns-Anchors.md#theorem)
with the [five-set core count](Three-Anchors-Five.md#theorem)
now permit three further units.

## Stahl's conjecture at rank five

**[All orders, all folds and arbitrary point weights](Stahl-Five.md#theorem).**
For $n\ge10$, $q\ge1$ and $0\le r\le4$, the price of
$5q-r+e(S)$ is $qn-2r+\sum_i e_i$. In particular the
ordinary marked price is $n-8+\sum_i e_i$. There are no
outstanding rank-five first-failure tests.

After `1881565be` the last [five rows on sixteen points](Upper-25-Last-Profile.md#theorem)
need eleven names and have only ten. [Choosing the three marks](Upper-25-Last-Profile.md#choosing-the-three-marks)
leaves disjoint ordinary projections. The same labeling on
thirteen points has to meet every pair bound. Its
[short projections](Upper-25-Palette-Thirteen.md#theorem)
and [singleton projection](Upper-25-Palette-Singleton.md#theorem)
give the weaker [singleton conditions](Upper-25-Three-Marks.md#theorem)
needed by the signed filling. The [last replays](Stahl-Five.md#checks-for-the-final-reduction)
give 225 refutations and 91,636 checked additions. Two separate
audits checked the new sign and palette arguments. The proof
uses finite computation and has no Lean formalization.

There is also a [second proof of the last case](Six-Names.md#theorem).
With nonstar completions, the five rows only have to cover
the points. Assign four names to centers and shorten the
[cycle when a center cannot pay](Six-Names.md#what-suffices-on-a-cycle).
After `ca5fe8090`, `six_names.py` gives [9,761 incidences at most](Six-Names.md#the-seven-incidence-gap)
without a suitable schedule, against 9,768 needed. The two
last palette replays also reproduced all 91,636 additions.
Next test the same choice of cycle length for other numbers
of rows and weights.

**Next questions.** Can the [opposite core reduction](Stahl-Five.md#from-the-original-colors-to-one-list-of-rows)
be made independent of the rank? What is the sharp cost
of saving one name on twelve or more points? See the
[common-realization essay](Common-Realization-Handoff.md#wild-bets-for-a-breakthrough)
for the earlier strategies. The results below record the
successive reductions and reusable lemmas.

### Eliminating the two extra rows

Among the [last fifteen profiles](Stahl-Five.md#excluding-the-last-fifteen-profiles),
[paying down to two units](Upper-25-Paying-Rows.md#result)
and [forcing two payments](Upper-25-Two-Short.md#forcing-two-payments)
exclude all twelve with $t=a+2$.

The two-triple argument orders names by choosing
[disjoint transversals with forbidden subsets](Upper-25-Two-Triples.md#the-order-lemma).
When both ordinary triples can have either sign,
[two consecutive additions with the same sign cancel](Upper-25-Two-Triples.md#projecting-the-two-row-signs).
On the remaining terms we can again move from all positive
to all negative names without crossing an occupied ridge.

### Five rows with four units

After `d3bb38e0d`, [using a class of size 697](Upper-25-Five-Rows.md#buying-one-more-assignment)
in addition to the classes above triangle size excludes both
such profiles at fifteen points. The [replay](upper25_five_rows.py)
checks ten choices of four names and ten cycle schedules.
This left $l=16$, $T=44444$ when $t=a+1$, handled above.

At $t=a+2$ two paid points can keep an ordinary site
[available for a fourth protected row](Upper-25-Four-Protected.md#removing-signs-at-the-unused-points).
Use this when all four unit marks lie in the same two rows.

### Paying down to two marks

**[Paying down to two marks](Residual-Payments.md#larger-orders)**
excludes seven more profiles and forces $15\le l\le18$.
After `d3bb38e0d`, `residual_payments.py` leaves 212 of 10,690
patterns when $t=a+2$. Except for one repeated marked triple
all the short rows left are ordinary and disjoint from the
rest. [Intersecting palettes after deleting an ordinary point](Ordinary-Deletion.md#theorem)
works for a separate four-set beside a protected triple or
a separate triple beside four-sets. The replay also gives a
[second proof at eighteen](Residual-Payments.md#a-second-exclusion-at-fourteen)
by 699 matching certificates and 19 payments. The [direct
payment proof](Upper-25-Paying-Rows.md#finding-a-payment)
works without this enumeration.

## Stahl at five through order nineteen

**[All folds and arbitrary point weights at nineteen](Nineteen-Cycles.md#theorem).**
In particular $\chi_{11}(KG(19,5))=49$ and the ordinary
marked price is $11+W$. After `1881565be` the
[cycle argument](Nineteen-Cycles.md#six-remaining-names)
uses the weight remaining after each failed payment to
choose the cycle length. The replay `residual_cycles.py`
checks the four schedules at two triples and fifteen choices
of assigned classes. The independent short-cycle replays
gave 1,019, 284,649 and 5,088 checked additions on thirteen
with two units, fourteen with two, and thirteen with three.
The only profile left by this step is now excluded by
[the price on sixteen points](Upper-25-Last-Profile.md#theorem).

## Stahl at five through order eighteen

**[Every fold and arbitrary point weights at eighteen](Eighteen.md#theorem).**
In particular $\chi_6(KG(18,5))=28$,
$\chi_{11}(KG(18,5))=46$ and the ordinary marked price is $10+W$.
At this stage the [joint first-failure tests](five.md#theorems)
had reduced to fold 11 at price $3n-8$ for $19\le n\le25$.

**[Fifteen remaining profiles](Eighteen.md#the-remaining-fifteen-profiles).**
After `48e0aae68` the [signed center calculation](Upper-25-Adaptive.md#the-sum-of-the-smallest-signed-counts)
leaves [27 profiles](Upper-25-Adaptive.md#replay) from 98 in
`upper25_adaptive.py`. The [majority theorem](Two-Column-Majority.md#paying-down-to-two-distinct-marks)
removes three. [Forcing large classes away from the marks](Upper-25-Unmarked.md#theorem)
removes seven more. At fourteen points the two remaining
lists are $23444,24444$. [Ordering the seven names](Upper-25-Fourteen-Pair-Triple.md#choosing-the-order)
lets us flip signs without meeting a term of the incoming cycle.
Thus $15\le l\le19$, $a=3,4$, $t=5,6$ and $t-a=1,2$.
The final argument retains three marks with five rows and four
units, or studies shorter rows when paying down to two units.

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
The [joint reduction](five.md#theorems) left **$3n-8$ at fold 11
on 19 through 25 points** after [order eighteen](Eighteen.md#theorem).
[The last fifteen profiles](Stahl-Five.md#excluding-the-last-fifteen-profiles)
settle these tests.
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

[The all-orders theorem](Stahl-Five.md#theorem) now gives the
price $qn-8$ for fold $5q-4$. For the intermediate reduction read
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
| [Rank five](Stahl-Five.md#theorem) | Price $qn-2r+W$ at fold $5q-r$ | All $n\ge10$, all marks and all $0\le r\le4$. Computer-assisted |
| [Four marks](four-marks.md#theorem) | Price $n-8+W$ for demand $1+e(S)$ | All $n\ge10$ at rank five, arbitrary mass on up to four points |
| [Rank-five loss at twelve](ten-losses.md#theorem) | **Ten** on each perfect matching, [at least 44 overall](Matching-44.md#theorem) | Any $W+3$ intersecting families, demand $1+e(S)$ with arbitrary marks |
| [Two flips](paired-steps.md#theorem) and [random faces](face-centering.md#theorem) | At $2k+2$ points, $d+e(S)$ costs $2d+2+W$ for arbitrary marks | $1\le d\le k$, either $k\le4d+1$ or $2d+1\ge11(k+1)^{2/3}$ |
| [Two weighted pairs](two-weighted-pairs.md#theorem) | At $2k+2$ points, demand $d+e(S)$ costs $2d+2+W$ for marks on at most four points | Every $k\ge2$, $1\le d\le k$, arbitrary mass on that support |
| [Unrestricted rank-four distance](distance.md#theorem) | **35 at eight, 30 at nine, 27 thereafter** | Fold $4q-3$, arbitrary weights. Gives leading coefficient 27 at residue three in every higher rank |
| [Sharp restricted distance](triangle-radius.md) | Exactly 27 from order ten onward | Unmarked. Every class either has a point missing at most three members, or lies in a triple-majority class |
| [All ranks](robustness.md) | Finite eventual polynomial description of the distance. [Leading coefficient](radius-core.md) reduces to rank $r+1$ | The smaller-trace constraints in the marked problem are essential to the lifting argument |

**The first-failure tests are now discharged.** The last line of
[five.txt](five.txt) gives a sufficient fold bound at each order
16 through 25. It records an intermediate reduction. The
[order-sixteen argument](Five-Lift-Parity.md#theorem) and the
[remaining profiles](Stahl-Five.md#excluding-the-last-fifteen-profiles)
exclude all these first failures and give unconditional prices.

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
