# Lean formalization: denominators of fractional chromatic numbers

Lean 4.36.0 with Mathlib v4.36.0. This Lake project verifies every theorem, lemma and corollary of
[Superexponential Denominators of Fractional Chromatic Numbers](../papers/01-fractional-chromatic-denominators/Superexponential-Denominators-of-Fractional-Chromatic-Numbers.pdf)
([source](../papers/01-fractional-chromatic-denominators/paper.tex)); Table 1 of the paper lists the Lean names, and [PROOF-AUDIT.md](../papers/01-fractional-chromatic-denominators/PROOF-AUDIT.md) classifies every claim.

The build contains no `sorry`, no `native_decide` and no custom axioms. Theorem B assumes feasible quotas. The soundness direction of Theorem 4.3 takes a fractional coloring of weight 6. Every audited theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; see [AXIOM-AUDIT.txt](AXIOM-AUDIT.txt). The trusted definitions are short: `FracDenom/Defs.lean` defines fractional colorings as nonnegative real weights on vertex subsets, vanishing off independent sets and covering every vertex at least once, and `fracChromaticNumber` as the infimum of their total weights. The theorem statements also use a few short auxiliary definitions, which a reader should check as well: `joinAB` and `eventMass` (`Basic.lean`), `DegLE` (`Split.lean`), and `IntColoring` with `intEvent` (`Integral.lean`).

## Main statements

The paper's headline results are single declarations in `Paper.lean`: `theorem_A` (Theorem A), `theorem_A'` (Theorem A′, exact forcing), `theorem_B` (Theorem B, realization, for the explicit graph `Realize.graph C out hq`) and `theorem_C` (Theorem C, an alias of `markuniversal`).

Proposition 6.1 of the paper (Theorem A with explicit constants), without the degree bound (`one_edge17` is the same with `Δ(G + e) ≤ 17`, `N ≥ 15990` and the constants `10152`, `5838`). The first line says that `r = 2^h` is the largest power of two with `1908 r + 1122 ≤ N`:

```lean
theorem FracDenom.one_edge_free (N : ℕ) (hN : 3030 ≤ N) :
    ∃ h : ℕ, 1908 * 2 ^ h + 1122 ≤ N ∧ N < 3816 * 2 ^ h + 1122 ∧
    ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
      fracChromaticNumber G = 6 ∧ 6 < fracChromaticNumber (G ⊔ edge u v) ∧
      fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q →
        4 * (2 ^ h) ^ (2 ^ h) ≤ q
```

Theorem A′ (exact forcing) is `theorem_A'` in `Paper.lean`; Theorem A as a whole is `theorem_A`. The asymptotic forms of Theorem A are `log_sd_theta` and `smallest_increase` (`Asymptotic.lean`), stated without a definition of `sd(N)`: every graph on `N` vertices has a denominator `q` with `log q ≤ ½ N log N`, and for `N ≥ 40608²` some graph with `Δ ≤ 17` has every denominator `q ≥ exp(N log N / 81216)`; likewise every positive change of `χ_f` is at least `exp(-N log N)`, and some one-edge change is positive and at most `exp(-N log N / 81216)`.

Theorem C (polytopes as projected optimal faces), in `Universal.lean`:

```lean
theorem FracDenom.markuniversal {m : ℕ} {R : Type} [Fintype R] [DecidableEq R]
    (A : R → Fin m → ℤ) (c : R → ℤ) (hne : ∃ x, Poly.Mem A c x)
    (hbox : ∀ x, Poly.Mem A c x → ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A₀ : Finset V)
      (B : Fin m → Finset V),
      fracChromaticNumber G = 6 ∧ DegLE G 17 ∧
      (∀ i, Disjoint A₀ (B i) ∧ DegLE (joinAB G A₀ (B i)) 17) ∧
      A₀.card = 2 ∧ (∀ i, (B i).card = 2) ∧
      (∀ s : ℕ, 1 ≤ s → ∀ z : Fin m → ℤ,
        (∃ lam : IntColoring G 6 s, ∀ i, (intEvent lam.w A₀ (B i) : ℤ) = z i) ↔
          ∀ r, ∑ i, A r i * z i ≤ c r * s) ∧
      (∀ x : Fin m → ℝ,
        (∃ f : FracColoring G, f.weight = 6 ∧ ∀ i, eventMass f.w A₀ (B i) = x i) ↔
          Poly.Mem A c x) ∧
      Fintype.card V ≤
        800000 * ((Fintype.card R + 1) * (Count.bitLen A c + 1) * (m + 3) ^ 2)
```

`IntColoring G 6 s` is a multiset of `6s` independent sets covering every vertex at least `s` times. `Count.bitLen A c` is the number of binary digits of `∑ r, (∑ i |A r i| + |c r|)`, so the last conjunct says the graph has size polynomial in the binary description of `A` and `c`. Theorem A′'s exact mass on the optimal face is `exact_mass6`. Corollary 8.1 is `semifreq` (`Semifreq.lean`). Corollary 6.2 is `nRise6_theta`. Lemma 3.1 is `ratio_test`, Lemma 3.2 is `fracChromaticNumber_eq_div`, and Lemma 4.2 is `row_eq` with `ind_out1`, `ind_out2` and `SymProg.sound`.

## Files

| File | Content |
|---|---|
| `Defs.lean` | Definitions (the trusted part) |
| `Basic.lean` | The optimum is attained; the clique lower bound; the veto lemma (Lemma 2.1) |
| `RatioTest.lean` | Lemma 3.1: the ratio test, shared by `Rational` and `Polytope` |
| `Hadamard.lean` | Hadamard's inequality `|det M| ≤ ∏ ‖Mᵢ‖` (`abs_det_le_prod_norm`) and `(det M)² ≤ c^c` for `0/1` matrices |
| `Rational.lean` | Lemma 3.2: `χ_f = p / q` with `0 < q ≤ |V|!` and `q² ≤ |V|^|V|`, by the ratio-test potential, the adjugate and Hadamard |
| `Asymptotic.lean` | The `Θ` forms of Theorem A: `log_sd_theta`, `smallest_increase`, from the scale arithmetic `log_scale` |
| `Map.lean` | Adding isolated vertices preserves `χ_f ≥ 1` |
| `Tables.lean` | Lemma 2.4: colorings of weight `b` of clique tables are balanced distributions on consistent selections, with event masses |
| `Labeled.lean` | Lemma 2.5: balanced distributions are label distributions with marginals `mult / b`; the indicator `ind` and the one-table probability formula `sum_pred` |
| `Split.lean` | Lemma 2.6: splitting tables into paths of copies; feasible distributions, table count, per-entry degree count |
| `Walsh.lean` | `W * W = 2^h • 1` for `W i j = (-1)^(i·j)` |
| `Signal.lean` | The signal graph with both clause gadgets (Figure 3), the gadget checks `gadget_sound`/`gadget_complete` and the CNF predicate `Sat3`: `R(u,v,h), R(h,w,T)` for three-literal and `R(u,v,T)` for two-literal clauses (`gadget2_sound`, `gadget2_complete`), used by the six-entry construction |
| `Palette6.lean` | Lemma 4.1: six-entry tables, the three rotations as a one-time pad, quotas in halves |
| `RowDevice.lean` | Lemma 4.2: the row device (`ind_out_sub`, `row_eq`, `ind_out1/2`), the comparison device as a row, symbolic count programs (`SymProg.sound`, and `SymProg.complete` with uniform free bits); used by `KeyProof` and `CountCircuit` |
| `Degree6.lean` | The per-entry degree count of the split six-entry system (`degree_split6`, `locDeg_vertex`) |
| `Realize.lean` | Theorem B (`circuit_universal`) and Theorem 4.3, the realization theorem: any quota circuit becomes a graph with `χ_f = 6` (`chi_eq`), `Δ ≤ 17` (`deg`, `deg_join`), optimal colorings ↔ quota-meeting distributions with `E = 2ν(o)` (`opt_sound`, `opt_complete`), integral version (`int_complete`), size (`card_Vtx`); unsplit form (`sound0`, `complete0`) |
| `Circuit.lean` | Circuits, their Tseitin CNF and the reduced CNF (`litR`, `sat'_iff`: three clauses per AND/OR-type gate, none per input; split as `lit3`/`lit2`, `sat2_iff_eqns`, one three- and two two-literal clauses per AND/OR-type gate); the Walsh circuit with `28r + h + 24` variables (`card_le'`) and at most `80r + 65` reduced clauses (`card_Cl'_le`), of which `5c₃ + 2c₂ ≤ 256r + 133` and `27c₃ + 12c₂ ≤ 1440r + 759` (`card_Cl52`, `card_Cl2712`) |
| `KeyProof.lean` | Lemmas 5.1 and 5.2: the forced mass `1/(8 r^r)` (every row a row device) and a quota-feasible distribution (the Walsh rows as the symbolic program `walshProg`, solved by `walsh_sol`, realized by `SymProg.complete`) |
| `Key6.lean` | Theorem A′ as an instance of `Realize`: `walsh_meets`, `walsh_forced`, `keyCard17` (at most `1692 r + 973` tables, degree at most `17`), `keyCard6` (unsplit, at most `318 r + 187` tables) |
| `Main.lean` | `upper_bound_half` (Hadamard's bound `q² ≤ N^N`) |
| `OneEdge.lean` | Lemma 2.2; Theorem A′ (`exact_mass6`); Proposition 6.1 (`one_edge_free`, `one_edge17`); Corollary 6.2; `one_edge_of_key`, `scale_aff` |
| `Carry.lean` | The carry chain: `∑ 2^j S_j = 0` iff bounded integer carries satisfy `C_j + S_j = 2 C_{j+1}`; signed binary digits |
| `Count.lean` | Count programs; Lemma 7.1 (`sumEq`) |
| `Binary.lean` | Lemma 7.2: the polytope program in binary (`binProg_sound`, `binProg_complete`) and its size (`card_BPV`, list-length bounds) |
| `CountCircuit.lean` | Lemma 7.3: half-quota circuits for count programs; equalities are row devices |
| `Integral.lean` | Integral colorings from families of trials |
| `Polytope.lean` | Rational points of bounded rational polytopes (`ratComb`) |
| `Universal.lean` | Theorem C as an instance of `Realize` (the count circuit of the binary polytope program), including the size bound `card_Vtx` |
| `Gordan.lean` | Finite generation via Dickson's lemma |
| `Semifreq.lean` | Corollary 8.1 |
| `Paper.lean` | The paper's headline Theorems A, A′, B, C as single declarations: `theorem_A`, `theorem_A'`, `theorem_B`, `theorem_C` |
| `Brooks.lean` | Brooks' theorem by Lovász's proof with edge-boundary connectivity (`brooks`); Lemma 6.3, the degree gap (`chi_gap`, `rise_needs_degree`) |

## Reproduce

Install [elan](https://github.com/leanprover/elan), then run in this directory:

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The last command prints the axiom audit recorded in `AXIOM-AUDIT.txt`.
