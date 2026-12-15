# Proof audit: Superexponential Denominators of Fractional Chromatic Numbers

Each claim of [paper.tex](paper.tex) (body in [graph_faces.tex](graph_faces.tex)) is classified by evidentiary scope. Numbers refer to the compiled paper.

- **[L]** Kernel-checked in [formal](../../formal/) (Lean 4.36.0, Mathlib v4.36.0; zero `sorry`, zero `native_decide`, zero custom axioms; axioms ⊆ {propext, Classical.choice, Quot.sound}, recorded in [AXIOM-AUDIT.txt](../../formal/AXIOM-AUDIT.txt)). Lean names are in the namespace `FracDenom`.
- **[C]** Cited from the literature, not proved here.
- **[W]** Written proof in the paper only.

| Claim | Status | Lean |
|---|---|---|
| Definitions of fractional coloring and `χ_f` | [L] | `FracColoring`, `fracChromaticNumber` (`Defs.lean`) |
| The optimum is attained | [L] | `exists_optimal` |
| Theorem A: `log sd(N) = Θ(N log N)` and the smallest positive one-edge change of `χ_f` is `exp(−Θ(N log N))`, the lower bound on `sd(N)` and upper bound on the change attained with `χ_f = 6`, `Δ ≤ 17` | [L] | `theorem_A` (bundles `log_sd_theta` and `smallest_increase`, the Θ forms with explicit constant `1/81216` for `N ≥ 40608²` and no definition of `sd`, together with `one_edge17`, `upper_bound_half`, `increase_ge'`); `log_scale` |
| Proposition 6.1: for `(C₁, C₀) = (1908, 1122)` or `(10152, 5838)`, `N ≥ C₁ + C₀`, `r` the largest power of two with `C₁r + C₀ ≤ N` (so `N < 2C₁r + C₀`), `χ_f(G) = 6 < χ_f(G + e) ≤ 6 + 1/(4r^r)` on `N` vertices, every denominator `≥ 4r^r`, and `Δ(G + e) ≤ 17` for the second pair | [L] | `one_edge_free`, `one_edge17`, `scale_aff` |
| History and the upper constant `½` (Chvátal–Garey–Johnson, Alon–Tuza–Voigt, Fisher, Larsen–Propp–Ullman, Bonamy et al., Xu–Zhu) | [C] | — |
| Theorem A′: for every power of two `r`, a graph on at most `10152r + 5838` vertices (unsplit, no degree bound: `1908r + 1122`) with `χ_f = 6` and two-vertex sets `A, B` whose event has mass exactly `1/(4r^r)` in every optimal coloring; `Δ(G'_r) ≤ 17`; the one-edge rise with denominators `≥ 4r^r` | [L] | `theorem_A'` (exact mass on the whole optimal face and the one-edge statement for that graph), `exact_mass6`, `keyCard17`, `keyCard6` |
| Theorem A and Proposition 6.1 (one-edge part): positive increases are `≥ N^{-N}` (Hadamard); a one-edge increase `≤ 1/(4r^r)`, `r` the largest power of two with `10152r + 5838 ≤ N`, exists | [L] | `increase_ge'`, `one_edge17` (both in `theorem_A`) |
| Corollary 6.2: `log k/log log k ≤ n(k) ≤ 345600 log k/log log k` for `k ≥ 24` | [L] | `nRise6_theta` |
| Theorem C (polytopes as projected optimal faces): `E(F(G)) = P` and integral optimal colorings at scale `s` realize exactly `sP ∩ ℤ^m`, with `χ_f = 6`, `Δ ≤ 17`, two-vertex marks; (c) at most `800000 (|R|+1)(L+1)(m+3)²` vertices, `L` the bit length, so size polynomial in the binary description | [L] | `theorem_C` (= `markuniversal`), `Universal.card_Vtx` |
| Theorem B (realization for circuits: `E(F(G)) = 2·(observation set)`, `χ_f = 6`, `Δ ≤ 17`, size `≤ 6(5 + 8n + 27c + 5J)`) | [L] | `theorem_B` (all of Theorem B for `Realize.graph`, incl. size `6(5 + 116n + 5J)`); `circuit_universal` (from `Realize.opt_sound`, `opt_complete`); integral part (b): `Realize.int_complete` |
| Corollary 8.1 (finitely generated monoids, with two-vertex marks, each `B_i` disjoint from `A₀`) | [L] | `semifreq`, `colorMonoid_fg`, `solMonoid_fg` |
| Lemma 2.1 (veto) | [L] | `fracChromaticNumber_joinAB_le`, `lt_fracChromaticNumber_joinAB` |
| Lemma 2.2 (one edge at a time) | [L] | `exists_one_edge`, `fracChromaticNumber_mono` |
| The six-vertex path example after Lemma 2.2 | [W] | — (an illustration) |
| The smallest instance after Theorem 4.3 (one input, quota `1/2`, 30 vertices; `χ_f(G + A×B) = 13/2`) | [W] | — (an illustration; the value `13/2` is certified by an exact primal–dual pair, `experiments/exact-rise-lp/certificate_13_2.json`, checked by `verify_certificate.py` in rational arithmetic; the argument for any choice of the last edge is written only) |
| Lemma 2.4 (nonempty table set, b >= 1, tables ↔ balanced distributions, event masses) | [L] | `TableSystem.fracChromaticNumber_eq`, `balanced_of_optimal`, `eventMass_eq_of_optimal`, `coloringOf_eventMass` |
| Lemma 2.5 (labels) | [L] | `LabeledSystem.balanced_of_feasible`, `feasible_of_balanced`, `eventProb_liftLab` |
| Lemma 2.6 (splitting preserves feasible label distributions and marked probabilities) | [L] | `LabeledSystem.feasible_split`, `feasible_unsplit`, `card_splitT_le`, `neighbor_split_le` |
| Lemma 3.1 (ratio test, shared by Lemma 3.2 and the rational points in Theorem C) | [L] | `ratio_test`; instances `exists_better_aux`, `Poly.ratio` |
| Lemma 3.2 (`χ_f = p/q` with `q ≤ N^{N/2}`, by Hadamard's inequality; the Lean statement also gives `q ≤ N!`) | [L] | `fracChromaticNumber_eq_div'`, `upper_bound_half`, `abs_det_le_prod_norm`, `det_sq_le_of_zero_one` |
| Tseitin encoding: satisfying assignments are the gate-consistent ones, determined by the inputs | [L] | `Circuit.sat_iff`, `Circuit.eq_of_eqns` |
| Signal graph and clause gadget (Figure 3) | [L] | `Signal.gadget_sound`, `gadget_complete`, `sat_of_proper`, `colOf_proper` |
| Lemma 4.1 (bounded palette with six-entry tables) | [L] | `Palette6.trials6_of_feasible`, `Palette6.feasible6_of_trials` |
| Lemma 4.2 (row device; symbolic count programs), used by Lemmas 5.1, 5.2 and 7.3 | [L] | `ind_out_sub`, `row_eq`, `row_eq'`, `SymProg.sound`, `SymProg.complete`; the Walsh rows are the program `walshProg` (`walsh_sol`, `walsh_excl`); used in `WalshCircuit.forced`, `trials_exist`, `Count.circ_sound` |
| Theorem 4.3 (part (b) concerns colorings of weight 6, optimal when quotas are feasible, quota circuit → graph with `χ_f = 6`, `Δ ≤ 17`, size `6(5 + 8n + 27c + 5J)`, marked masses `2ν(o)`, integral version; unsplit form) | [L] | `Realize.chi_eq`, `opt_sound`, `opt_complete`, `int_complete`, `deg`, `deg_join`, `card_Vtx`, `sound0`, `complete0`, `card_tab0`; instances `keyCard17`, `keyCard6` (Theorem A′) and `Universal.*` (Theorem C) |
| `W² = rI` for the Walsh matrix | [L] | `Walsh.W_mul_W`, `WalshCircuit.Wr_mul_Wr` |
| Four-address Walsh calculation and shared-variable example in Section 7 | [W] | Illustrations |
| Lemma 5.1 (forcing: observed mass `1/(8r^r)`) | [L] | `WalshCircuit.forced` |
| Lemma 5.2 (existence of quota-feasible trials) | [L] | `WalshCircuit.trials_exist`, `rest_le` |
| Circuit size `≤ 60r` | [L] | `WalshCircuit.card_le` |
| Section 6 (Theorem A′ as an instance of Theorem 4.3): reduced Tseitin CNF split into three- and two-literal clauses (`5c₃ + 2c₂ ≤ 256r + 133`, `27c₃ + 12c₂ ≤ 1440r + 759`, `29r + 23` variables), the two-vertex gadget `R(u,v,T)` for two-literal clauses, at most `1692r + 973` tables (`318r + 187` unsplit), degree `≤ 17`, the values and the scale `10152r + 5838 ≤ N < 20304r + 5838` | [L] | `Circuit.sat2_iff_eqns`, `WalshCircuit.card_Cl52`, `WalshCircuit.card_Cl2712`, `Signal.gadget2_sound`, `Signal.gadget2_complete`, `WalshCircuit.card_le'`, `keyCard17`, `keyCard6`, `degree_split6`, `one_edge_of_key`, `scale_aff`, `fracChromaticNumber_map` (padding) |
| Lemma 7.1 (equality of sums by an array) | [L] | `Count.sumEq_sound`, `Count.sumEq_complete`, `Count.transport` |
| Lemma 7.2 (the binary polytope program: carry chain, slack digits, size) | [L] | `Count.binProg_sound`, `Count.binProg_complete`, `Count.card_BPV`, `Count.binProg_eqs_len`, `Count.binProg_adds_len`, `Carry.iff` |
| Lemma 7.3 (half-quota circuits) | [L] | `Count.circ_sound`, `Count.circ_complete` |
| The vertex count `≤ 800000 (|R|+1)(L+1)(m+3)²` in the proof of Theorem C (per-device costs, `≤ 1482 + 770616β`) | [L] | `Universal.card_Vtx`, `card_CV_eq`, `card_QJ_eq`, `Count.card_BPV`, `binProg_eqs_len`, `binProg_adds_len`, `binProg_zeros_len` |
| Lemma 6.3 (degree gap: `Δ ≤ d`, `d ≥ 3` ⇒ `χ_f ≤ d` or `χ_f ≥ d + 1`; a rise from 6 into (6,7) needs `Δ ≥ 7`), with Brooks' theorem (Lovász's proof) | [L] | `chi_gap`, `rise_needs_degree`, `Brooks.brooks`, `Brooks.exists_xyz`, `Brooks.extend` |
| Integral chain in the proof of Theorem C (trials → rotations → entries → multisets) | [L] | `LabeledSystem.alloc`, `TableSystem.intColoring_of_family`, `Palette6.family6` |
| Rational points of bounded rational polytopes (real completeness) | [L] | `Poly.ratComb` |
| Dickson's lemma step in Corollary 8.1 | [L] | `solMonoid_fg` (via `Pi.wellQuasiOrderedLE`) |
| The monoid example with generators `(1,0,0), …, (3,1,0)` | [W] | — (an illustration) |

## Notes

1. **Theorem A′.** `theorem_A'` states, for the graph of `exact_mass6` (at most `10152r + 5838` vertices, two-vertex marked sets), the exact mass on the whole optimal face, the bounds on the joined graph and the one-edge rise with denominators `≥ 4r^r`. The bounded-degree case of Proposition 6.1 uses the padded graph of `one_edge17`.
2. **Corollary 6.2, upper bound.** The paper takes the least `h` with `4r^r ≥ k`; `nRise6_theta` takes the least `h` with `24k ≤ r^r`. Both give the stated bound; the paper's estimate is written out in full.
3. **Lemma 3.2.** The paper proves `q ≤ N^{N/2}` (the formalization also records `q ≤ N!`) by the potential `|support| + |non-tight rows|`, the adjugate and Hadamard's inequality (`Hadamard.lean`, from Mathlib's volume-form bound), exactly as in `Rational.lean`; the improvement step is the ratio test of Lemma 3.1 (`RatioTest.lean`), which `Polytope.lean` uses as well. The lower-order improvements of Alon–Tuza–Voigt and Xu–Zhu are cited, not proved.
