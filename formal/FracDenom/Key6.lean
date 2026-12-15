/-
Theorem A′ as an instance of the realization theorem.

The Walsh circuit of `KeyProof.lean`, with every quota `1/2` and the observed variable `obs`,
is compiled by `Realize.lean`.  `trials_exist` gives a quota-meeting distribution
(`walsh_meets`), and `forced` evaluates the observation in every quota-meeting distribution
(`walsh_forced`).  So every balanced distribution of the split system gives the marked event
probability `1 / (24 r^r)`, with at most `1692 r + 973` tables and maximum degree at most `17`
after the marked sets are joined (`keyCard17`); the unsplit system has at most `318 r + 187`
tables and no degree bound (`keyCard6`).
-/
import FracDenom.KeyProof
import FracDenom.Realize

open Finset

set_option linter.unusedSectionVars false

namespace FracDenom

open WalshCircuit Palette6 LabeledSystem

/-- Quotas out of two (all `1/2`). -/
def hq6 {h : ℕ} : J h → ℕ := fun _ => 1

lemma hq6_le {h : ℕ} (j : J h) : hq6 j ≤ 2 := by simp [hq6]

lemma hq6_div {h : ℕ} (j : J h) : (hq6 j : ℝ) / 2 = 1 / 2 := by simp [hq6]


variable {h : ℕ}

/-! ### The Walsh circuit as a quota circuit

Theorem A′ is the realization theorem (`Realize.lean`) applied to the Walsh circuit with
every quota `1/2` and the observed variable `obs`.  `trials_exist` supplies a quota-meeting
distribution, and `forced` evaluates the observation in every one. -/

open Realize

lemma walsh_meets : ∃ (p : Ωt h → ℝ) (σ : Ωt h → WV h → Bool),
    Meets (circuit (h := h)) outJ hq6 p σ := by
  obtain ⟨p, σ, hp, htot, hsat, -, hq⟩ := trials_exist (h := h)
  exact ⟨p, σ, hp, htot, fun ω _ => (circuit.sat_iff _).1 (hsat ω),
    fun j => (hq j).trans (hq6_div j).symm⟩

lemma walsh_forced {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → WV h → Bool}
    (hm : Meets (circuit (h := h)) outJ hq6 p σ) :
    pr p σ WV.obs / 3 = (1 / 24) / ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by
  obtain ⟨-, -, heq, hq⟩ := hm
  have hf := forced p σ (fun ω h0 => eq_val ((circuit.sat_iff _).2 (heq ω h0)))
    (fun j => (hq j).trans (hq6_div j))
  have e : pr p σ WV.obs = Ex p σ (fun τ => ind (τ .obs)) := rfl
  rw [e, hf]
  have hR : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h) := by positivity
  field_simp; ring

lemma card_J (h : ℕ) : Fintype.card (J h) = 4 * 2 ^ h + 5 := by
  simp only [J, Fintype.card_sum, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
    Fintype.card_fun, Fintype.card_fin]
  ring

/-- **The key lemma with six-entry tables, with marked sets of two entries each.** -/
theorem keyCard17 (h : ℕ) : ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T),
    Fintype.card T ≤ 1692 * 2 ^ h + 973 ∧ ∃ C : TableSystem T 6,
    ∃ tA tB : T, ∃ EA EB : Finset (Fin 6), tA ≠ tB ∧ EA.card = 2 ∧ EB.card = 2 ∧
      (∃ μ, C.Balanced μ) ∧
      (∀ μ, C.Balanced μ → TableSystem.eventProb μ tA tB EA EB =
        (1 / 24) / ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) ∧
      DegLE (joinAB C.graph (TableSystem.mark tA EA) (TableSystem.mark tB EB)) 17 := by
  obtain ⟨p, σ, hm⟩ := walsh_meets (h := h)
  refine ⟨SplitT (links (circuit (h := h)) outJ), inferInstance, inferInstance, ?_,
    (Realize.split (circuit (h := h)) outJ hq6).toTables, tA' _ _, tB' _ _ WV.obs, _, _,
    tA'_ne_tB' _, card_entries_vertex _, card_entries_vertex _,
    ⟨_, (complete hq6_le hm).choose_spec.1⟩, fun μ hμ => ?_, deg_join hq6_le WV.obs⟩
  · have hS := card_splitT (C := circuit (h := h)) (out := outJ)
    have hV := card_le' (h := h)
    have hCl := card_Cl2712 (h := h)
    have hJ := card_J h
    omega
  · obtain ⟨p', σ', hm', hev⟩ := sound hq6_le hμ
    rw [hev, walsh_forced hm']

/-- **The key lemma with six-entry tables, without splitting**: at most `318 r + 187` tables
and no degree bound.  This gives the best constant in Theorem A when the maximum degree is
not restricted. -/
theorem keyCard6 (h : ℕ) : ∃ (T : Type) (_ : Fintype T) (_ : DecidableEq T),
    Fintype.card T ≤ 318 * 2 ^ h + 187 ∧ ∃ C : TableSystem T 6,
    ∃ tA tB : T, ∃ EA EB : Finset (Fin 6), tA ≠ tB ∧ EA.card = 2 ∧ EB.card = 2 ∧
      (∃ μ, C.Balanced μ) ∧
      (∀ μ, C.Balanced μ → TableSystem.eventProb μ tA tB EA EB =
        (1 / 24) / ((2 ^ h : ℕ) : ℝ) ^ (2 ^ h)) := by
  obtain ⟨p, σ, hm⟩ := walsh_meets (h := h)
  have hc0 : ∀ o : WV h, ((sys (circuit (h := h)) outJ hq6).entries (tB6 o) S0).card = 2 ∧
      ((sys (circuit (h := h)) outJ hq6).entries tA6 S0).card = 2 := by
    intro o
    have e : ∀ x : Signal.U (WV h) (circuit (h := h)).Cl3 (circuit (h := h)).Cl2,
        (sys (circuit (h := h)) outJ hq6).entries (Sum.inl x) S0 =
          univ.filter fun e : Fin 6 => (vlab6 e).1 = 0 := by
      intro x; ext e; simp [LabeledSystem.entries, S0, system6_lab_inl]
    exact ⟨by rw [e]; exact card_vlab6_color 0, by rw [e]; exact card_vlab6_color 0⟩
  refine ⟨Tab (circuit (h := h)) (J := J h), inferInstance, inferInstance, ?_,
    (sys (circuit (h := h)) outJ hq6).toTables, tA6, tB6 WV.obs, _, _,
    by simp [tA6, tB6], (hc0 WV.obs).2, (hc0 WV.obs).1,
    ⟨_, (complete0 hq6_le hm).choose_spec.1⟩, fun μ hμ => ?_⟩
  · have hT := card_tab0 (C := circuit (h := h)) (J := J h)
    have hV := card_le' (h := h)
    have hCl := card_Cl52 (h := h)
    have hJ := card_J h
    omega
  · obtain ⟨p', σ', hm', hev⟩ := sound0 hq6_le hμ
    rw [hev, walsh_forced hm']

end FracDenom
