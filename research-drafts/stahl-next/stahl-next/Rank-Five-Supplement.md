# Additional finite checks through order sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The first-failure reduction can apply the weighted price on smaller grounds only after those orders have been excluded. This supplement follows those dependencies, from the orders below sixteen through the deficient four-set and the last eleven-point profile at sixteen. It accompanies the seven-stage [rank-five replay](Rank-Five-Replay.md#proof-locations-and-jobs) for [the all-orders theorem](Stahl-Five.md#theorem).

## Run the supplement

Run from this directory on the shared Math machine.

```bash
leancap-run bash replay-rank-five-supplement.sh
leancap-run bash replay-rank-five-supplement.sh weights lift
```

The script accepts its path from any working directory. Use Python 3.12 with assertions enabled and a C++17 compiler. The default compiler is `g++` with `-O3 -march=native`. Set `CXX` or `CXXFLAGS` for your compiler and platform. The `lift` stage uses `python-sat==1.9.dev27` with Glucose 4 and MiniSat 2.2. Run with Bash directly outside the shared Math machine. The mathematical reductions establish the hypotheses for each finite test.

## First failures through fifteen

At ten, complementary pairs give the price directly. At eleven, Erdős–Ko–Rado and the first-failure reduction suffice. At twelve use the diversity proof with its shadow charges and three-mark bound. At thirteen use the three-mark certificates plus the two rounds of diversity and center comparisons. At fourteen and fifteen the argument successively reduces large weights, assigns unit weights to centers, and removes the remaining profiles. The grouped `arithmetic` stage runs the Python reductions at thirteen, fourteen and fifteen, including the eleven-point loss bound of 85. [Normalization](five.md#normalization-and-capacities) · [Grouped dispatch](five.py#L340)

| Check in `small` | Use in the proof |
|---|---|
| The 27 shadow charges and `trace_bound.py` | The order-twelve charge table and the elimination of weight supported on at most three points. [Diversity](twelve.md#how-many-exceptions-can-be-afforded) · [Three-mark price](trace-bound.md#exact-price-for-three-marked-points) |
| `three_thirteen.py`, `paired_thirteen.py` | The thirteen-point support reduction and the five-pair price used to rule out four common four-sets at two unit centers on fifteen points. [Three marks](three-thirteen.md#how-to-check-the-calculation) · [Five pairs](paired-thirteen.md#checking-the-rainbow-square) · [Four lists](four-cores-fifteen.md#matching-the-ordinary-points) |
| `five_losses.cpp`, `six_losses.cpp`, `ten_losses.cpp`, `hexagon.py` | Local matching loss bounds, with ten retained losses used throughout both the order-fifteen and order-sixteen deletion arguments. [Five losses](five-losses.md#two-finite-sign-inequalities) · [Six losses](six-losses.md#theorem) · [Ten losses](ten-losses.md#replay-totals) · [Hexagon](hexagon.md) |
| `six_centers.cpp`, `triple_fourteen.py` | Matching purchases on twelve points and the removal of a triple weight at fourteen. [Six lists](six-centers.md#counting-perfect-matchings) · [Triple weight](six-centers.md#a-triple-mark-at-fourteen) |
| `square_cover.cpp`, `cycle_cover.cpp` at budgets 11, 12, 6 and 7, and `triple_lists.cpp` | Cycle and list estimates for the four- and five-class comparisons. The longer thirteen-point cycle bound is used in the five-small-class proof at sixteen. [Unit reduction](unit-fifteen.md#replaying-the-reduction) · [Thirteen-point cycle](cycle-cover.md#covering-all-completions) · [Four-class exclusion](four-small.md#replay) · [Order sixteen](Lower-Five.md#charging-subsets-of-the-three-centers) |
| `mixed_lists.cpp`, `strict_lists.cpp`, `last_triples.cpp` | Final list purchases and the exclusions of repeated surplus assignments used before the unpaid-unit calculation. [Matching pools](mixed-lists.md#choosing-a-pool) · [Double surplus](strict-lists.md#theorem) · [Last triple lists](last-triples.md#three-remaining-comparisons) · [Unpaid marks](unpaid-fifteen.md#replay) |
| `fifteen_repairs.py` | Checks the short-list example that requires the explicit four-exception hypothesis, and the strengthened matching lemma that protects the unavailable mark. [Proof repairs at fifteen](Fifteen-Repairs.md#independent-check) |

## First failure at sixteen

The main `sixteen` stage checks mass ten, most of mass nine, the six-unit projection bills, the exterior-conflict price, and the ten-point cube and final parity refutations. The following stages supply the remaining finite inputs on this route. The shorter-trace and rank-four loss bounds also enter the exterior-conflict step. The bridge runner supplies `triangle_orders.py` and `triangle_one.cpp` for the triangle boundary calculation. [Main replay](Rank-Five-Replay.md#proof-locations-and-jobs) · [Order sixteen theorem](Five-Lift-Parity.md#theorem) · [Rank-four loss bound](Multiple-Loss.md#theorem) · [Bridge runner](replay-rank-five-bridges.sh)

| Stage | Checks | Use in the proof |
|---|---|---|
| `traces` | Two-vertex tail bounds, `triangle_boundary.py`, `opposite_eight.py`, `matching44.py` | Tail sizes, the common deletion restriction and the aggregate loss floor used before restricting the number of small classes. [Tail comparison](Opposite-Repairs.md#the-eleven-point-test-works-at-all-twelve-orders) · [Tail graph](Triangle-Orders.md#charging-only-small-classes-at-sixteen) · [Opposite restrictions](Opposite-Eight.md#two-opposite-restrictions) · [44 losses](Matching-44.md#theorem) |
| `traces` | `trace_selection.py`, `trace_completion.py`, and `trace-audit/arithmetic.py`, `selection.py`, `pools.cpp` | The repaired mass-nine simultaneous selection and its use at masses eight and below. The three trace-audit outputs are compared with their archived logs. The pool test includes a pair overlapping a triple. The 25 unresolved orientations in the four-triple check are an intermediate count handled in the written audit. [Mass nine](Opposite-Repairs.md#choosing-the-traces-together) · [Completing the selection](Trace-Completion.md#the-order-of-selection) · [Trace audit, sections 3–10](trace-audit/Trace-Audit.tex) |
| `weights` | `lower16_five.py`, `lower16_paid.py`, `lower16_800.cpp`, `lower16_unit_profiles.py`, `lower16_block.py` | Five small classes, an unpaid unit, the size-799 bound and the exclusions of mass eight, the double and seven units. [Small classes](Lower-Five.md#theorem) · [Unpaid unit](Lower-Paid.md#theorem) · [800-member test](Lower-Eight-Hundred.md#from-58-exceptions-to-a-common-pair) · [Mass eight](Lower-Mass-Eight.md#the-last-budget) · [Unit profiles](Lower-Units.md#exhaustion) · [Seven units](Lower-Seven.md#two-columns-with-a-repeated-point) |
| `weights` | `lower16_six_block.py`, `lower16_six_columns.py`, `distinct_leaf_centers.py --selection 7 8 9`, `three_pencils.py`, and the five-unit comparisons `distinct_leaf_centers.py --five` and `size_369.py` | Exclude marked Hilton–Milner centers, price the columns, orient triangles and fixed traces, and force three distinct centers, which excludes six units. The five-unit arguments bound the ordinary assignments for the exterior price. [Marked centers](Lower-Six-Block.md#selection-with-only-one-possible-debt-per-triangle) · [Columns](Lower-Six-Columns.md#three-columns-against-five-colors) · [Two extra assignments](Distinct-Leaf-Centers.md#matching-two-further-excesses) · [Three pencils](Three-Pencils.md#theorem) · [Five units](Distinct-Leaf-Centers.md#five-units-with-three-excesses-and-one-ordinary-assignment) |
| `lift` | `lower16_cores.py`, `lower16_extension.py`, `lower16_surplus.py`, `lower16_split.py`, `exterior_links.py` | Lower bounds on transversal counts, the four-extension repair estimates, exclusion of a single empty core and the two-empty-core reduction to the trimmed profile. The exterior-link calculation retains the same deletion count on every projection. [Core bound](Lower-Cores.md#theorem) · [Extension bounds](Lower-Extension.md#approximating-one-family) · [Surplus-color cases](Lower-Surplus.md#the-four-cube-check) · [Split edges](Lower-Split.md#finite-proof) · [Exterior links](Exterior-Links.md#a-link-bound-in-arbitrary-rank) |
| `lift` | `Five-Lift-Witness.py` | The singleton-center restriction on the eleven-point profile, used when constructing signed faces for the final parity contradiction. [Witness refutations](Five-Lift-Witness.md#finite-proof-of-the-contradiction) · [Signed faces](Five-Lift-Faces.md#the-local-setting) · [Parity](Five-Lift-Parity.md#finite-conclusion) |

## Checked runs

The smaller-order checks passed on 28 December. The ten-loss search matched its published 606,828,866 nodes, 195,879 exact vector sums and 126,042,743 allocations. All four cycle runs matched their published counts at every depth, including 144,569,177 prefixes for budget twelve. The order-fifteen repair test checked all 206,640 allowed instances of the protected-point matching lemma. [Matching totals](ten-losses.md#replay-totals) · [Thirteen-point cycles](cycle-cover.md#covering-all-completions) · [Fourteen-point cycles](paired-fourteen.md#theorem) · [Order-fifteen repairs](Fifteen-Repairs.md#independent-check)

The `traces`, `weights` and `lift` stages all exited successfully on 28 December. The arithmetic, selection and pool transcripts matched the archive byte for byte, including 152,663 matching-pool configurations. The six-mark test verified 22, 696 and 752 decorated systems. The split-edge check refuted all 83 instances with 89,850 checked additions. The two singleton witness refutations checked 4,925 and 118,688 additions. [Trace audit archive](trace-audit/README.md#independent-checks)
