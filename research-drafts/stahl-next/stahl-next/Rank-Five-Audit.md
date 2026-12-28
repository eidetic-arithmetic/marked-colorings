# Reconstructing the size-five proof

**Jason Gray and Nick Etz**

Research and verification assisted by OpenAI models.

[Theorem](Stahl-Five.md#theorem) · [Seven original groups](Rank-Five-Replay.md#proof-locations-and-jobs) · [Supplement through sixteen](Rank-Five-Supplement.md#first-failures-through-fifteen) · [Thread guide](README.md)

## Scope and protocol

The input is private main at `6eefe3779`. The argument concerns **all** integer folds, all orders at least ten and arbitrary nonnegative integral point weights. There are three distinct obligations. The written reductions must map every putative counterexample into the tested range. The programs must cover that range, including symmetry reductions. The final integer comparisons, enumerations and propositional refutations must succeed. A transcript documents the last obligation and some of the second. Each use of a restriction below keeps the original names unless an explicit operation changes them.

Use Python 3.12 with assertions, NumPy, `python-sat==1.9.dev27`, Bash and a C++17 compiler. Run these commands here, using the shared resource queue.

```bash
leancap-run bash replay-rank-five.sh
leancap-run bash replay-rank-five-supplement.sh
leancap-run bash replay-rank-five-bridges.sh
leancap-run python3 -B rank_five_frontier.py
leancap-run python3 -B comparison_orientations.py
leancap-run python3 -B rank-five-audit/archived-rup.py
leancap-run python3 -B rank-five-audit/replay-rup.py
```

The [additional upper-order runner](replay-rank-five-bridges.sh) separates the following dependencies.

* `prices` includes the [eleven-vertex graph enumeration](rainbow-greedy.md#replay), the [two direct order-28 comparisons](ORDER28.md#certificate-and-replay), [two-list sizes](Upper-Wedges.md#a-sharp-two-list-inequality) and the 26 [two-erasure tests](Rainbow-Joint.md#erased-centers-on-21-ordinary-points). The last tests have fewer erasures than the 180 in `upper_damage.py`.
* `conflicts` supplies [triangle losses](Triangle-Orders.md#simultaneous-demands), the [rank-four bound](Multiple-Loss.md#the-last-three-savings-cases) and [exterior rank prices](Upper-25-Tradeoff.md#theorem). The original `cores` group calls the [weight-five calculation](Upper-25-Five.md#final-restriction). Importing helper functions from the other modules does not run their distinct maxima at [six](Upper-25-Six.md#deletion-bill), [seven](Upper-25-Seven.md#deleting-centers) or [eight through ten](Upper-25-Balance.md#theorem), including the [triple centers](Upper-25-Mass.md#removing-ordinary-centers).
* `rows` supplies the [unprojected ten-point test](Upper-25-Three-Rows.md#ten-points-and-three-or-four-empty-cores), [marked first column](Five-Lift-Marked.md#replay), [covers](Five-Lift-Cover.md#theorem), [all-weight argument](Eleven-All-Weights.md#optional-finite-checks), [exceptional square](Upper-25-Square.md#finite-check), [palette growth](Upper-25-Palette-Growth.md#core-degree-test) and the earlier [surplus](One-Column-Blocks.md) and [interval](Opposite-Intervals.md#replay) counts. The three projected ten-point instances in the original group do not substitute for the four unprojected ones.

## What descends

Put $b=5q-r$, $q\ge1$, $0\le r\le4$. The target $qn-2r$ drops by two as $b$ drops by one within this block. Given a saving, remove two names, drop the least name on each list missing both and insert the least unused surviving name on each list that lost both. A neighbor of an insertion avoided the two removed names and had to drop the inserted name if it ever held it. Disjoint lists of size $b$ guarantee enough names. Consequently a saving reaches $5q-4$. Applying the same operation to copies of the natural coloring gives the upper bound.

Choose least $n$, then least $q$ there. Matching and Kneser give $n>10$ and $q>1$. Pad to $qn-9$ and complete centered colors to stars, including any empty colors. If $a_i\ge q$ stars are centered at $i$, restricting off $i$ saves at smaller order. If every $a_i>0$, removing a complete layer saves at smaller $q$. Thus $w_i=q-1-a_i\ge0$, with maximum $q-1$. Removing stars leaves $n-9+W$ names for $1+w(S)$, where $W=\sum_i w_i$. Minimize $W$ with each $w_i\le q-1$. If its maximum is $h$, adding $h-w_i$ stars at each point gives a uniform saving at $5h+1$, so $h=q-1$. A centered color would permit consuming one positive unit or restricting off an ordinary point. Hence all remaining colors can be enlarged to maximal nonstars.

Conversely completion at the largest weight converts a marked saving at **any** residue to a uniform saving with $q$ increased by that largest weight. Once uniform savings are excluded, adding the indicated stars realizes the marked optimum. This also explains precisely when a smaller-order result is available during the proof. [Normalization](five.md#normalization-and-capacities) · [Minimality](heavy.md#theorem)

## Where order fifteen needed repair

Two inferences at the audit input need additional cases. In the
[short-list case](Fifteen-Repairs.md#short-lists-at-a-marked-center),
charge at most 281 forces a common triple only with the length
proviso. In [the Hall argument](Fifteen-Repairs.md#keeping-the-unavailable-point)
the unavailable mark must survive the third deletion. The
[new test](fifteen_repairs.py) is separate from the arithmetic replay.
Both corrections are in the live proofs. No historical replay by
itself tests either inference.

## Which size-four theorem enters

The [size-four independent audit](../../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md#fresh-finite-replay) gives the distinction between formula reconstruction and proof replay. Its later [57-margin certificate](../../stahl-four-all-orders/independent-audit-2026-12-23/PriceKernelAudit.md#scope) supersedes the earlier eight-row status. The ingredient for the deficiency argument is the **three-saving loss of 126** from [Multiple-Loss](Multiple-Loss.md#theorem), with $k=4$ and $a=9$. It is stronger here than the ordinary price statement. It does not require the entire one-saving loss proof. In particular, [the correction for marked sites](Marked-Radius-Audit.md#original-and-retained-orders) matters when reviewing the pair counts. The independent sets of the whole graph are charged only once. A charge that also retains the marked demand uses the ordinary induced graph and the actual support size.

## Replaying the seven groups

Checked from private main at `6eefe3779` with the additional groups at `52a99edf0`. All seven original groups and all three bridge groups finished successfully. The [supplement](Rank-Five-Supplement.md#run-the-supplement) and an independent RUP check are separate obligations.

| Group | Fresh check | What must follow in the proof |
|---|---|---|
| Arithmetic | All 236 lines of [five.txt](five.txt) byte for byte, including 961 profiles | The row at $Q=3$ restricts the first failure to orders 16 through 25. The reduction uses a joint first failure, so smaller orders are available at every fold. |
| Upper | 149 union patterns at a pair, 47 joint tests, 123 triples and seven fours, 36 double placements, three mixed traces and 180 damaged sides | The two-erasure run in the bridge adds 26 tests. The assignment of labels to unmarked centers and the order of the price deductions matter. |
| Sixteen | Mass-nine bills and matching tables, exterior maximum 111, three projected cubes and 3,372 parity cases | At least $126-111=15$ deficient four-sets have no five-extension choice. At most five lie entirely in the support of the five units. Hence an unmarked first column can be chosen. |
| Cores | 14,940 initial profiles, 16 distinct terminal rows, 1,114 residual budgets, stable-set runs with 1,019, 284,649, 5,088 and 76,053 additions | The retained rows have size two to four, and their incidence degrees dominate the new point demands. Stable-set cuts use the indicated ground and weight, with the equality cases proved separately. |
| Profiles | 7,529 patterns at six unprescribed names and 1,603 at seven on thirteen points. At later orders 27 survivors from 98, in gap counts 3, 17 and 7 | The three gap counts alone would not identify the final profiles. The actual size strings are needed. |
| Final | Ten plans and ten schedules. Five palette totals of 25,865, 15,120, 18,274, 16,902 and 15,475 | Two coincident shapes are excluded for each variant. The other 225 refutations use 91,636 checked additions. |
| Alternatives | Maximum 9,761 without a schedule, against 9,768 required | The [six-name argument](Six-Names.md#the-seven-incidence-gap) gives a second end to the sixteen-point residual case. It uses nonstar completion. |

### Order of the upper bounds

Use the [paid centers](paid-centers.md) before the weight cuts depending on them. For the orders above 26 the lower bound of six marked points can be used. In the six-mark case, make the [ordered repair](ordinary-paths.md) before charging the lists. If no tight survivor remains, minimality fails. Otherwise the only possible survivor forces the marked Hilton–Milner replacement on the same cover. Pricing 30 through 36 does not require excluding triples first. At 29 the fifteen profiles use mass at most ten and the no-triple bound. They precede the one-double cut at 16 through 28. At 26 the [discount](Upper-26.md) limits the number of **distinct** marked Hilton–Milner centers. Multiple classes at a center are still counted in the [program](upper26_prices.py). Counting only one copy would strengthen the inequality without justification.

### What the incidence projection keeps

Write $X$ for a deficient four-set, so exactly $w(X)$ families disappear on restriction off $X$. For a surviving family, $y$ is in the intersection of its restricted members exactly when $X+y$ is a member of the original family. In the reverse direction it meets every member, hence maximality adds it. Absence of a five-extension choice bounds the intersection by four. Coverage of $X+y$ gives at least $1+w_y$ occurrences in the list of intersections.

When deleting singleton cores, an incidence at a retained point persists even if its family vanishes. Keep that prescription, replacing only deleted points by fresh points within the row. The empty family can serve no sites so this is a relaxation. Using distinct points in each row is possible at every retained order. Each payment reduces the number of names and the weight by one, and each ordinary deletion with a singleton reduces the number of names and the order by one. Thus $z+t=l-5+a$ is preserved. At equality $\sum |R_i|=l+a$ every degree is forced. These facts explain which rows may be repeated and which demands can be decreased when testing the last profile.

## The joins to the last fifteen profiles

Run `leancap-run python3 -B rank_five_frontier.py`. The [check](rank_five_frontier.py) uses the actual lists from the original budget and selection routines. It compares sets of rows to the written proof, including the allowance and excess at every [unmarked-center case](Upper-25-Unmarked.md#theorem). There are eight low-weight rows and ten rows in the separate thirteen-point matching test. The signed center calculation has 193 inputs, 175 survivors and, after the additional restrictions, 98 inputs for adaptive selection. The latter leaves 1,153 type counts distributed over 27 profiles. The following disjoint sets exhaust their actual keys $(l,a,T)$.

| Count | Condition and exclusion |
|---:|---|
| 3 | [All fours](Two-Column-Majority.md#paying-down-to-two-distinct-marks) with $l=3a+8$ and $t=a+2$ |
| 7 | [One further row](Upper-25-Unmarked.md#theorem), $t=a+3$ |
| 2 | [Fourteen points](Upper-25-Fourteen-Pair-Triple.md#the-three-profiles-on-fourteen-points), $a=3$ |
| 10 | [Paying down to two units](Upper-25-Paying-Rows.md#result) |
| 2 | [Two short rows](Upper-25-Two-Short.md#theorem) |
| 2 | [Four assignments](Upper-25-Five-Rows.md#theorem) |
| 1 | [Three marks after one payment](Upper-25-Last-Profile.md#choosing-the-three-marks) |

At the last profile the checker independently assigns every positive point to $1+w_x$ of the five labeled rows. Ordinary points occur once and are interchangeable within the unfilled slots. It tries every payment and every choice of three marks containing the residual support. All 1,000 double-and-two-unit placements allow the short projections. Of the 10,000 four-unit placements, 9,750 allow only short projections, 240 allow both alternatives and ten require the singleton. Thus the latter case really is needed by this split.

For the last palette shapes, take the four one-site names as vertices. Each point required in two of them is an edge of a loopless multigraph. After the center memberships and the partner are chosen the four degrees are fixed. Choose two multiplicities at vertex zero. The last one there is forced, then the remaining triangle degrees force its edge multiplicities uniquely. This enumeration gives exactly the original 47 shapes after name permutations. The check also decodes all their sites and verifies their point degrees, including the partner. Two shapes have coincident sites.

## Two ways of sharing a choice at sixteen

The [matching exchange](Trace-Exchange.md#the-four-triples-at-sixteen) proves the four-triple obstruction by adjoining each class's actual core to its trace before applying Hall's theorem. The exchange brings in a retained class through a pair outside the competing traces. At the final eleven-point profile the [single orientation](Comparison-Orientations.md#two-exceptional-pairs-suffice-in-every-dimension) kills every ordered comparison space at once. These are separate uses of simultaneous choice.

## Independent clause checks

Run the two scripts in [rank-five-audit](rank-five-audit). The [standalone C++ checker](rank-five-audit/rup-check.cpp) never invokes a SAT solver. For an addition $C$ it temporarily sets every literal of $C$ false, propagates units and requires a conflict. It undoes the temporary trail and adds the proved clause. Binary implications and two watched literals implement propagation. Retaining a deleted clause is sound since it is a consequence of the inputs. The [checker tests](rank-five-audit/test-rup.py) compared against full scans on 250 seeded short traces, including 201 rejected invalid additions. They also passed with undefined-behavior sanitization.

The [archive driver](rank-five-audit/archived-rup.py) first runs every original input test with the supplied hint sequences. It then separates the licensed input clauses and discards every hint, keeping the order of additions. All **27 stored certificates** verified to the empty clause, totaling 1,311,231 input clauses and 224,228 additions. This includes earlier alternate routes through the smaller orders. The choice of a sufficient route in the main proof does not require all of those alternatives.

The [new proof driver](rank-five-audit/replay-rup.py) reuses the original formula generators. It obtains proofs with Glucose 4, checking each from the emitted input file in a separate process. For shared weighted formulas it ignores empty markers between conditional solves, verifies every nonempty addition globally, then checks a contradiction under each activation list separately. Other instances must have an immediate input contradiction or an explicitly checked empty clause.

| Group | Runs | Input clauses | Additions |
|---|---:|---:|---:|
| Seven cube lifts | 7 | 1,790,609 | 1,179,439 |
| Singleton witnesses | 2 | 91,902 | 123,615 |
| Split edges and path | 84 | 12,757,822 | 231,215 |
| Negative entries and conditional cases | 221 | 22,870,192 | 531,345 |
| Rainbow and double | 213 | 37,813,038 | 3,161,175 |
| Damaged sides | 209 | 45,786,717 | 415,313 |
| Two and three columns | 7 | 2,063,457 | 407,888 |
| Stable sites | 62 | 2,758,327 | 373,407 |
| Square | 11 | 93,276 | 81,715 |
| Last two palette arguments | 225 | 60,215,328 | 292,205 |
| **Total** | **1,041** | **186,240,668** | **6,797,317** |

Of these, 892 terminate with an explicit empty clause, one is inconsistent by input propagation and 148 use 3,279 activation conflicts. These totals count the generated proof streams. In particular the palette streams include additions during clause loading, whereas the historical programs bootstrap the solver first and stop when the checker reaches contradiction. The first palette stream has 408 loading steps followed by the same 1,539 additions as the historical proof. Thus the 292,205 above and the 91,636 historical additions refer to different cuts of the proof streams.

### Fingerprints of the checked inputs

A second full run at `b66e2cbdb` reproduced the seven numerical fields for each of the 1,041 case names. The [manifest](rank-five-audit/fingerprints.tsv) records that run, using Python 3.12.14 and the solver version above. The last three fields are SHA-256 hashes of the exact DIMACS file with its padded header, the ASCII proof stream including the final newline and the file of conditional goals. A dash indicates no goals. Ten coincident-site cases give direct contradictions and emit no formula. The group totals and these ten notices are omitted from the manifest.

```bash
out=$(mktemp)
leancap-run python3 -B rank-five-audit/replay-rup.py --fingerprints > "$out" &&
  awk -F '\t' 'NF == 11' "$out" | diff -u rank-five-audit/fingerprints.tsv -
```

The manifest itself has SHA-256 `a85cd3e1eebc09ccb019cdc9295036e87f4221eccaaa95f9898c19ee2e0a5e99`. A change in clause order or solver output can change a fingerprint. The validity test is the separate propagation check on the corresponding input and proof.

## Verdict

The size-five formula holds for all positive folds and for the arbitrary nonnegative integral markings in [Stahl-Five](Stahl-Five.md#theorem), using the two order-fifteen repairs above. Checked through `402650484`, with all seven original groups, three bridge groups, the [supplement](Rank-Five-Supplement.md#checked-runs) and the additional tests. The [ten-loss check](ten-losses.md#replay-totals) reached 1,273 orbits, 606,828,866 nodes, 195,879 sums and 126,042,743 allocations. The [protected-deletion check](Fifteen-Repairs.md#independent-check) passed all 206,640 instances. The [orientation regression](Comparison-Orientations.md#independent-regression) reproduced both old parity counts and checked the structural classification on 248,535 configurations.

The computation checks the indicated finite propositions. Identification of first failures, structural estimates, the reduction of the actual sites to the tested formulas and the signed-face fillings use mathematical arguments. The new clause checker is independent of the generating solver and shares the source of the formulas. This is a computer-assisted proof, with no claim of a full Lean formalization.
