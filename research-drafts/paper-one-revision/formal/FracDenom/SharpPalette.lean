/-
Three is the least palette: a graph with `χ_f = 3` that forces an event of mass `1/2`, while no
graph with `χ_f ≤ 2` does.
-/
import FracDenom.Sectors
import FracDenom.SharpLower

open Finset

namespace FracDenom.Sharp

open Sectors

/-- Two wires that disagree and are true equally often; the third wire is false. -/
def halfSys : Sys (Fin 3) (Fin 2) Unit where
  lit c j := if c = 0 then (j, true) else (2, decide (j ≠ 2))
  eqn _ := (0, 1)

lemma half_ok : ∀ τ : Fin 3 → Bool, halfSys.Ok τ ↔ (τ 2 = false ∧ τ 0 = !τ 1) := by
  unfold Sys.Ok ExistsUnique Holds halfSys; decide

lemma half_meets : halfSys.Meets (fun _ : Fin 2 => (1 / 2 : ℝ))
    (fun o w => decide (w ≠ 2 ∧ (o = 0 ↔ w = 0))) where
  nonneg _ := by norm_num
  total := by simp
  ok o _ := (half_ok _).2 (by revert o; decide)
  count _ := by simp [halfSys]; decide

lemma half_forced {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {σ : Ω → Fin 3 → Bool}
    (h : halfSys.Meets p σ) : ∑ o ∈ univ.filter (fun o => σ o 0 = true), p o = 1 / 2 := by
  have hc := h.count ()
  have hsum : ∑ o ∈ univ.filter (fun o => σ o 0 = true), p o
      + ∑ o ∈ univ.filter (fun o => σ o 1 = true), p o = 1 := by
    rw [← h.total, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun o _ => ?_
    by_cases h0 : p o = 0
    · simp [h0]
    have := ((half_ok _).1 (h.ok o h0)).2
    cases h1 : σ o 1 <;> simp [this, h1]
  change ∑ o ∈ univ.filter (fun o => σ o 0 = true), p o =
    ∑ o ∈ univ.filter (fun o => σ o 1 = true), p o at hc
  linarith

/-- **Three is the least palette.** -/
theorem least_palette :
    (∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (A B : Finset V),
      fracChromaticNumber G = 3 ∧
        ∀ f : FracColoring G, f.weight = 3 → eventMass f.w A B = 1 / 2) ∧
    ∀ (b : ℕ) (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (A B : Finset V), fracChromaticNumber G = b →
        (∀ f : FracColoring G, f.weight = b → eventMass f.w A B = 1 / 2) → 3 ≤ b := by
  refine ⟨⟨_, inferInstance, inferInstance, graph halfSys, markA, markB 0,
    chi_eq halfSys half_meets, fun f hf => ?_⟩, fun b V _ _ G A B hχ h => (half_needs hχ A B h).1⟩
  obtain ⟨Ω, _, p, σ, hm, hx⟩ :=
    (transfer_real halfSys (fun w => eventMass f.w markA (markB w))).1 ⟨f, hf, fun _ => rfl⟩
  rw [← hx 0]; exact half_forced hm

end FracDenom.Sharp
