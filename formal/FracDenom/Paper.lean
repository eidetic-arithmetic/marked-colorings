/-
The headline theorems of the paper, each as one declaration.

`theorem_A`, `theorem_A'`, `theorem_B` and `theorem_C` state Theorems A, A′, B and C of
"Superexponential Denominators of Fractional Chromatic Numbers" in the form the paper gives
them, assembled from the results proved elsewhere in the library.  `theorem_A` and
`theorem_C` restate existing results; `theorem_A'` derives the one-edge statement for the
exact-forcing graph itself from the veto lemma; `theorem_B` bundles the realization theorem for
the explicit graph `Realize.graph C out hq`, including its integral part and the size bound
`6 (5 + 116 n + 5 J)`.
-/
import FracDenom.OneEdge
import FracDenom.Asymptotic
import FracDenom.Main
import FracDenom.Realize
import FracDenom.Universal

open Finset SimpleGraph

namespace FracDenom

/-- **Theorem A.**  `log sd(N) = Θ(N log N)`, and the smallest positive one-edge change of `χ_f`
on `N` vertices is `exp(-Θ(N log N))`.  The conjuncts are: the precise form with maximum degree
at most `17` (`one_edge17`): for `N ≥ 15990`, with `r = 2^h` the largest power of two such that
`10152 r + 5838 ≤ N` (equivalently `10152 r + 5838 ≤ N < 20304 r + 5838`), a one-edge rise from
`χ_f = 6` into `(6, 6 + 1/(4 r^r)]` with every denominator at least `4 r^r`; since
`r > (N - 5838)/20304`, this gives `log(4 r^r) ≥ (1/20304 - o(1)) N log N`; the upper bound
`q² ≤ N^N` on a denominator of every graph (`upper_bound_half`), that is
`log sd(N) ≤ ½ N log N`; the lower bound `N^{-N}` on every positive change
(`increase_ge'`); and the two `Θ` statements themselves, with explicit constants, in a form that
needs no definition of `sd`: `log_sd_theta` (`N log N / 81216 ≤ log sd(N) ≤ ½ N log N` for
`N ≥ 40608²`) and `smallest_increase` (the smallest positive one-edge change lies between
`exp(-N log N)` and `exp(-N log N / 81216)` for `N ≥ 40608²`). -/
theorem theorem_A :
    (∀ N : ℕ, 15990 ≤ N →
      ∃ h : ℕ, 10152 * 2 ^ h + 5838 ≤ N ∧ N < 20304 * 2 ^ h + 5838 ∧
      ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
        fracChromaticNumber G = 6 ∧ 6 < fracChromaticNumber (G ⊔ edge u v) ∧
        fracChromaticNumber (G ⊔ edge u v) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
        DegLE (G ⊔ edge u v) 17 ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (G ⊔ edge u v) = p / q →
          4 * (2 ^ h) ^ (2 ^ h) ≤ q) ∧
    (∀ N : ℕ, ∀ G : SimpleGraph (Fin N),
      ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ q ^ 2 ≤ N ^ N ∧ fracChromaticNumber G = p / q) ∧
    (∀ N : ℕ, ∀ G G' : SimpleGraph (Fin N),
      fracChromaticNumber G < fracChromaticNumber G' →
      1 / ((N : ℝ) ^ N) ≤ fracChromaticNumber G' - fracChromaticNumber G) ∧
    (∀ N : ℕ,
      (∀ G : SimpleGraph (Fin N), ∃ p : ℤ, ∃ q : ℕ, 0 < q ∧ fracChromaticNumber G = p / q ∧
        Real.log q ≤ (N : ℝ) * Real.log N / 2) ∧
      (1649009664 ≤ N → ∃ G : SimpleGraph (Fin N), DegLE G 17 ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber G = p / q →
          (N : ℝ) * Real.log N / 81216 ≤ Real.log q)) ∧
    (∀ N : ℕ,
      (∀ G G' : SimpleGraph (Fin N), fracChromaticNumber G < fracChromaticNumber G' →
        Real.exp (-((N : ℝ) * Real.log N)) ≤ fracChromaticNumber G' - fracChromaticNumber G) ∧
      (1649009664 ≤ N → ∃ G : SimpleGraph (Fin N), ∃ u v : Fin N, u ≠ v ∧ ¬ G.Adj u v ∧
        fracChromaticNumber G = 6 ∧ DegLE (G ⊔ edge u v) 17 ∧
        0 < fracChromaticNumber (G ⊔ edge u v) - fracChromaticNumber G ∧
        fracChromaticNumber (G ⊔ edge u v) - fracChromaticNumber G ≤
          Real.exp (-((N : ℝ) * Real.log N / 81216)))) :=
  ⟨one_edge17,
    fun N G => by simpa [Fintype.card_fin] using upper_bound_half G,
    fun N G G' hlt => by simpa [Fintype.card_fin] using increase_ge' hlt,
    log_sd_theta, smallest_increase⟩

/-- **Theorem A′ (exact forcing).**  For `r = 2^h`, a graph `G` on at most `10152 r + 5838`
vertices with `χ_f = 6` and disjoint pairs `A, B` such that every optimal fractional coloring
gives the event mass exactly `1/(4 r^r)`; joining `A` to `B` keeps the maximum degree at most `17`
and puts `χ_f` in `(6, 6 + 1/(4 r^r)]`; and some intermediate graph `H` with a non-edge `uv`
has `χ_f(H) = 6 < χ_f(H + uv) ≤ 6 + 1/(4 r^r)`, every denominator of `χ_f(H + uv)` being at least
`4 r^r`. -/
theorem theorem_A' (h : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      Fintype.card V ≤ 10152 * 2 ^ h + 5838 ∧ Disjoint A B ∧ A.card = 2 ∧ B.card = 2 ∧
      fracChromaticNumber G = 6 ∧
      (∀ f : FracColoring G, f.weight = 6 →
        eventMass f.w A B = 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h))) ∧
      DegLE (joinAB G A B) 17 ∧
      6 < fracChromaticNumber (joinAB G A B) ∧
      fracChromaticNumber (joinAB G A B) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
      ∃ H : SimpleGraph V, ∃ u v : V, u ≠ v ∧ ¬ H.Adj u v ∧ G ≤ H ∧ H ⊔ edge u v ≤ joinAB G A B ∧
        fracChromaticNumber H = 6 ∧ 6 < fracChromaticNumber (H ⊔ edge u v) ∧
        fracChromaticNumber (H ⊔ edge u v) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
        ∀ p : ℤ, ∀ q : ℕ, 0 < q → fracChromaticNumber (H ⊔ edge u v) = p / q →
          4 * (2 ^ h) ^ (2 ^ h) ≤ q := by
  obtain ⟨V, _, _, G, A, B, hcard, hAB, hA, hB, hχ, hmass, hdeg⟩ := exact_mass6 h
  have hR : (0 : ℝ) < 4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by positivity
  have hεpos : (0 : ℝ) < 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by positivity
  obtain ⟨f, hf⟩ := exists_optimal G
  have hf6 : f.weight = 6 := hf.trans hχ
  have hup : fracChromaticNumber (joinAB G A B) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
    have := fracChromaticNumber_joinAB_le f hAB
    rwa [hf6, hmass f hf6] at this
  have hlow : 6 < fracChromaticNumber (joinAB G A B) := by
    have := lt_fracChromaticNumber_joinAB hAB (fun g hg => by
      rw [hmass g (hg.trans hχ)]; exact hεpos)
    rwa [hχ] at this
  obtain ⟨H, u, v, huv, hnadj, hGH, hHle, hH, hHe⟩ :=
    exists_one_edge (le_joinAB A B) (c := 6) hχ.le hlow
  have hH6 : fracChromaticNumber H = 6 :=
    le_antisymm hH (hχ ▸ fracChromaticNumber_mono hGH)
  have hHup : fracChromaticNumber (H ⊔ edge u v) ≤ 6 + 1 / (4 * ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) :=
    (fracChromaticNumber_mono hHle).trans hup
  refine ⟨V, inferInstance, inferInstance, G, A, B, hcard, hAB, hA, hB, hχ, hmass, hdeg, hlow,
    hup, H, u, v, huv, hnadj, hGH, hHle, hH6, hHe, hHup, fun p q hq hpq => ?_⟩
  have h1 := denom_ge (b := 6) (by exact_mod_cast hHe) (by exact_mod_cast hHup) hq hpq
  have hR' : (0 : ℝ) < ((4 * (2 ^ h) ^ (2 ^ h) : ℕ) : ℝ) := by positivity
  rw [one_div, inv_mul_eq_div] at h1
  rw [one_le_div (by exact_mod_cast hR')] at h1
  exact_mod_cast h1

open Realize in
/-- **Theorem B (realization).**  For a quota circuit with a quota-meeting distribution, the
explicit graph `Realize.graph C out hq` has `χ_f = 6` and maximum degree at most `17`; its marked
pairs keep the degree at most `17` when joined; (a) optimal fractional colorings and
quota-meeting distributions correspond with `E_{A,B_o} = 2 ν(o)` for every variable `o`; (b) lists
of `2s` trials meeting the quotas exactly give integral optimal colorings at scale `s` with the
right event counts; and the graph has at most `6 (5 + 116 n + 5 J)` vertices. -/
theorem theorem_B {Var J : Type} [Fintype Var] [DecidableEq Var] [Fintype J] [DecidableEq J]
    (C : Circuit Var) (out : J → Var) (hq : J → ℕ) (hh : ∀ j, hq j ≤ 2)
    (hfeas : ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → Var → Bool),
      Meets C out hq p σ) :
    fracChromaticNumber (graph C out hq) = 6 ∧ DegLE (graph C out hq) 17 ∧
    (markA C out hq).card = 2 ∧
    (∀ o, (markB C out hq o).card = 2 ∧ Disjoint (markA C out hq) (markB C out hq o) ∧
      DegLE (joinAB (graph C out hq) (markA C out hq) (markB C out hq o)) 17) ∧
    (∀ f : FracColoring (graph C out hq), f.weight = 6 →
      ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (σ : Ω → Var → Bool), Meets C out hq p σ ∧
        ∀ o, eventMass f.w (markA C out hq) (markB C out hq o) = 2 * pr p σ o) ∧
    (∀ (Ω : Type) [Fintype Ω] (p : Ω → ℝ) (σ : Ω → Var → Bool), Meets C out hq p σ →
      ∃ f : FracColoring (graph C out hq), f.weight = 6 ∧
        ∀ o, eventMass f.w (markA C out hq) (markB C out hq o) = 2 * pr p σ o) ∧
    (∀ (s : ℕ) (τ : Fin (2 * s) → Var → Bool), (∀ k, C.Eqns (τ k)) →
      (∀ j, (univ.filter fun k => τ k (out j) = true).card = hq j * s) →
      ∃ lam : IntColoring (graph C out hq) 6 s, ∀ o,
        intEvent lam.w (markA C out hq) (markB C out hq o) =
          (univ.filter fun k => τ k o = true).card) ∧
    Fintype.card (Vtx C out) ≤ 6 * (5 + 116 * Fintype.card Var + 5 * Fintype.card J) := by
  obtain ⟨Ω, _, p, σ, hm⟩ := hfeas
  refine ⟨chi_eq hh hm, deg hh, card_markA, fun o => ⟨card_markB o, disjoint_marks o,
    deg_join hh o⟩, fun f hf => ?_, fun Ω _ p σ hm => opt_complete hh hm,
    fun s τ heq hquota => int_complete hh τ heq hquota, ?_⟩
  · obtain ⟨p', σ', hm', hev⟩ := opt_sound hh f hf
    exact ⟨_, inferInstance, p', σ', hm', hev⟩
  · have h1 := card_Vtx (C := C) (out := out)
    have h2 := C.sum_wc_le (a := 27) (b := 12) (by norm_num)
    omega

/-- **Theorem C (polytopes as projected optimal faces)** is `markuniversal`. -/
alias theorem_C := markuniversal

end FracDenom
