# Replaying the rank-five finite checks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

The [rank-five theorem](Stahl-Five.md#theorem) uses exact arithmetic, finite enumerations and SAT refutations. Run [replay-rank-five.sh](replay-rank-five.sh) to repeat the checks below from the sources and certificate tables in this checkout. The written reductions establish the hypotheses of the programs.

## Checked run

At `26b933bea` the arithmetic transcript again compared byte for
byte with all 236 lines of `five.txt`. The six remaining stages
ran together with the script from `e9044416e` and exited successfully.
For the two final palette programs the five addition totals were
25,865, 15,120, 18,274, 16,902 and 15,475. There were 235 lines
for shapes and variants, 225 nonempty refutations and **91,636**
checked additions. The combined run also completed the alternative
six-name argument. See [scope](#scope) for the reductions outside
this replay.

## Running the replay

Use Bash and Python 3.12 with assertions enabled. The `arithmetic` stage uses NumPy. Stages `upper`, `sixteen`, `cores`, `profiles` and `final` use `python-sat==1.9.dev27` with Glucose 4 and Minisat 2.2. Stage `sixteen` also needs a C++17 compiler, `g++` by default. Set `CXX` to use another compiler with compatible builtins. Existing Python environments can supply both packages. To set up a fresh one when starting in this directory, run these commands.

```bash
python3 -m venv /tmp/stahl-five-replay-venv
source /tmp/stahl-five-replay-venv/bin/activate
python3 -m pip install numpy 'python-sat==1.9.dev27'
```

On the shared Math machine run the suite through the resource queue.

```bash
leancap-run bash replay-rank-five.sh
leancap-run bash replay-rank-five.sh cores profiles final
leancap-run bash replay-rank-five.sh final
```

The first command runs every stage. The second runs the later core and row calculations, including the adaptive selection. The third runs the five-row assignment check and the two final palette checks. The wrapper accepts its path from any working directory. Outside the shared Math machine, run it with `bash` directly. It stops on a failed check and runs each selected stage once in the order shown by `--help`. Each stage is independently runnable. The source enumeration and SAT proof generation start afresh, and C++ executables are built in a temporary directory. The grouped arithmetic alone can take about an hour. Its output is compared line for line with [five.txt](five.txt), whose final row leaves $Q=3$ precisely at orders 16 through 25.

## Proof locations and jobs

| Stage | Finite checks | Location in the proof |
|---|---|---|
| `arithmetic` | [Grouped replay](five.py), including the mass and multiplicity checks and the order 26–28 price tables | [Joint first-failure tests](five.md#theorems), [mass at most ten](mass-ten.md#replay-and-final-cases), [weight at most two per point](no-triple.md#replay), [at most one double](one-double.md#replay), and the price checks at [26](Upper-26.md#replay), [27](Upper-Layers.md#replay) and [28](ORDER28.md#certificate-and-replay) |
| `upper` | [Order-27 prerequisites](replay-order27.sh), [triangle caps](upper_triples.py), [four-cover bounds](upper_four.py), [remaining large-class caps](upper_hard.py), and the [order-26 rainbow group](replay-order26.sh) | [Common degrees at 27](Upper-Layers.md#replay), [order-26 class sizes](Upper-26.md#replay), and [shared rainbow palettes](Rainbow-Joint.md#proof). The shared unit-block and rainbow scripts run once. |
| `sixteen` | [Triangle profiles](triangle_sixteen.cpp) and [mass-ten bills](ten16.py). At mass nine, [one exceptional class](four16.py), [two exceptional classes](two16.py), [remaining charges](high16.py), [final comparisons](nine16.py), and [two-pair](opposite_pairs.cpp), [seven-list](seven_lists.cpp) and [three-trace](opposite_three.cpp) matchings. At lower mass, [distinct-center bills](distinct_leaf_centers.py), [exterior conflicts](exterior_spectrum.py), [ten-point cube](Five-Lift.py), and [twelve-bit parity](five_lift_parity.py). | [Mass ten](Sixteen-Triangles.md), [mass nine](Opposite-Repairs.md#mass-nine-is-impossible-at-sixteen), [distinct centers](Distinct-Leaf-Centers.md#the-joint-bill), [choice of the deficient four-set](Exterior-Spectrum.md#the-joint-computation), [trimmed profile](Five-Lift.md#the-finite-test), and [last pair obstruction](Five-Lift-Parity.md#finite-conclusion) |
| `cores` | [Shorter traces](upper25_cores.py), [five-extension conflict](upper25_five.py), [deficient-row incidence check](upper25_deficient.py), [budget](upper25_quartic_budget.py), [overlap](upper25_overlap.py), and the four [stable-cycle arguments](upper25_stable_budget.py) | [Transversal bound](Upper-25-Cores.md#theorem), [choice of deficiency](Upper-25-Five.md#theorem), [four extensions](Upper-25-Deficient.md#the-finite-incidence-check), [singleton deletion](Upper-25-Quartic.md#result), [overlap calculation](Upper-25-Overlap.md#numerical-inputs), and [reservations after paying singleton cores](Upper-25-Quartic-Budget.md#replay) |
| `profiles` | [Two columns](upper25_two_columns.py), [three columns](upper25_three_columns.py), [13-point matching](upper25_thirteen.py), [signed center counts](upper25_center_restriction.py), and [adaptive row selection](upper25_adaptive.py) | [Two-column price](Upper-25-Two-Columns.md#theorem), [three-column finite check](Upper-25-Three-Columns.md#replay), [exhaustion at thirteen](Seventeen.md#exhaustion-at-thirteen), [prefix compatibility](Upper-25-Center-Restriction.md#compatibility-between-prefixes), and [27 survivors of 98 profiles](Upper-25-Adaptive.md#replay). Written arguments using majority, unmarked centers and the order-14 exclusion yield the [final fifteen](Eighteen.md#the-remaining-fifteen-profiles). |
| `final` | [Four assignments](upper25_five_rows.py), [ordinary palette](upper25_palette_thirteen.py), and [singleton projection](upper25_palette_singleton.py) | [Four units and five rows at fifteen](Upper-25-Five-Rows.md#the-two-checks) and the [last profile at sixteen](Upper-25-Last-Profile.md#the-price-after-payment), using the [ordinary](Upper-25-Palette-Thirteen.md#verification) and [singleton](Upper-25-Palette-Singleton.md#verification-on-the-exceptional-shapes) palette bounds |
| `alternatives` | [Residual payments](residual_payments.py), [residual cycles](residual_cycles.py), and [six-name incidence bound](six_names.py) | [Paying down to two marks](Residual-Payments.md#larger-orders), [shorter cycles through order nineteen](Nineteen-Cycles.md#the-other-five-row-and-six-row-tests), and the [seven-incidence gap](Six-Names.md#the-seven-incidence-gap) in the last rank-five profile |

The final palette scripts generate and replay refutations by reverse unit propagation. Across five variants on 47 shapes, the documented run refutes 225 instances and checks 91,636 additions. The five-row assignment test checks ten selections and ten cycle schedules. [Final check counts](Stahl-Five.md#checks-for-the-final-reduction)

## Scope

For the later reconstruction, run the [additional groups](Rank-Five-Audit.md#scope-and-protocol)
as well. They include the [orders through sixteen](Rank-Five-Supplement.md),
the other mass-dependent conflict bounds and the separate
[`Five-Lift.py --upper` test](Upper-25-Three-Rows.md#ten-points-and-three-or-four-empty-cores).

The proof starts from the [minimum-mass first failure](heavy.md#theorem). The replay uses the combined arithmetic plus the subsidiary groups listed above. The smaller orders have additional finite checks, including [ten losses on a matching](ten-losses.md#theorem) and the [unit-mark reduction at fifteen](unit-fifteen.md#replaying-the-reduction), whose commands are in the linked proofs. The order-16 stage covers the indicated bills, matching tables and last lift. For the other order-16 checks, see the [six-mark selections](Distinct-Leaf-Centers.md#matching-two-further-excesses) and the [mass-nine selection argument](Opposite-Repairs.md#choosing-the-traces-together). The [first-failure proof](Stahl-Five.md#from-the-original-colors-to-one-list-of-rows) and [final two-unit and two-short-row arguments](Stahl-Five.md#excluding-the-last-fifteen-profiles) supply the mathematical reductions between these finite checks.
