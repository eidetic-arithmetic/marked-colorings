/-
Exact recovery of an integral list from a coloring. In particular the graph
preserves holes in a projected trial semigroup, even before degree reduction.
-/
import FracDenom.Direct

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom

/-- Label the copies in a finite multiset without losing the count of any event. -/
lemma list_of_counts {Ω : Type} [Fintype Ω] (n : Ω → ℕ) {s : ℕ} (ht : ∑ o, n o = s) :
    ∃ g : Fin s → Ω, (∀ k, n (g k) ≠ 0) ∧ ∀ P : Ω → Prop, ∀ [DecidablePred P],
      (univ.filter fun k => P (g k)).card = ∑ o ∈ univ.filter P, n o := by
  let e : Fin s ≃ (Σ o, Fin (n o)) :=
    (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_sigma,Fintype.card_fin] using ht)).symm
  refine ⟨fun i => (e i).1, fun i => Nat.ne_of_gt (Fin.pos (e i).2), fun P _ => ?_⟩
  calc
    _ = ∑ i, (if P (e i).1 then 1 else 0 : ℕ) := by simp
    _ = ∑ z : (Σ o, Fin (n o)), (if P z.1 then 1 else 0 : ℕ) :=
      Equiv.sum_comp e (fun z => if P z.1 then 1 else (0 : ℕ))
    _ = _ := by
      rw [Fintype.sum_sigma, Finset.sum_filter]
      refine Finset.sum_congr rfl fun o _ => ?_
      by_cases h : P o <;> simp [h]

namespace Direct
open Sectors
variable {W C E : Type} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    [Fintype E] [DecidableEq E] (Y : Sys W C E)

def ListCounts {s : ℕ} (x : W → ℕ) (σ : Fin s → W → Bool) : Prop :=
  (∀ k, Y.Ok (σ k)) ∧ (∀ e, x (Y.eqn e).1 = x (Y.eqn e).2) ∧
    ∀ w, (univ.filter fun k => σ k w = true).card = x w

/-- Anchor zero has exactly s copies. At other anchors, the selectors and rows
can be coupled differently without affecting the recovered list. -/
theorem decode_int {s : ℕ} (hs : 1 ≤ s) (l : IntColoring (graph Y) 3 s) :
    ∃ σ : Fin s → W → Bool, ListCounts Y (fun w => intEvent l.w markA (markB w)) σ := by
  let f := IntColoring.toFrac hs l
  let μ := fun φ : T W C → Fin 3 => f.w (TableSystem.selSet φ) / (↑(3 : ℕ) : ℝ)
  let n := fun φ : T W C → Fin 3 => if φ anchor = 0 then l.w (TableSystem.selSet φ) else 0
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hf : f.weight = (↑(3 : ℕ) : ℝ) := IntColoring.toFrac_weight hs l
  have hμ : (system Y).Balanced μ := (system Y).balanced_of_optimal (by norm_num) f hf
  obtain ⟨hm,he⟩ := sound hμ
  have hp (φ) : prob μ φ = (n φ : ℝ) / s := by
    by_cases h : φ anchor = 0 <;> simp [prob,n,μ,h,f,IntColoring.toFrac]
    ring
  have ht := hm.total
  simp_rw [hp] at ht
  rw [← Finset.sum_div, div_eq_iff hs'.ne',one_mul] at ht
  obtain ⟨g,hg,hP⟩ := list_of_counts n (s := s) (by exact_mod_cast ht)
  have hevent (w : W) :
      ∑ φ ∈ univ.filter (fun φ => trial φ w = true), prob μ φ =
      (intEvent l.w markA (markB w) : ℝ) / s := by
    rw [← IntColoring.toFrac_event hs, (system Y).eventMass_eq_of_optimal (by norm_num) f hf, he w]
    push_cast
    ring
  refine ⟨fun k => trial (g k), fun k => hm.ok _ ?_, fun e => ?_, fun w => ?_⟩
  · rw [hp]; exact div_ne_zero (by exact_mod_cast hg k) hs'.ne'
  · have h := hm.count e
    rw [hevent,hevent] at h
    exact_mod_cast (div_left_inj₀ hs'.ne').mp h
  · rw [hP (fun φ => trial φ w = true)]
    have h := hevent w
    simp_rw [hp] at h
    rw [← Finset.sum_div] at h
    exact_mod_cast (div_left_inj₀ hs'.ne').mp h

theorem transfer_int_iff {s : ℕ} (hs : 1 ≤ s) (x : W → ℕ) :
    (∃ l : IntColoring (graph Y) 3 s, ∀ w, intEvent l.w markA (markB w) = x w) ↔
    ∃ σ : Fin s → W → Bool, ListCounts Y x σ := by
  constructor
  · rintro ⟨l,hx⟩
    rw [← funext hx]
    exact decode_int Y hs l
  · rintro ⟨σ,hok,hc,ht⟩
    obtain ⟨l,hl⟩ := transfer_int Y σ hok (fun e => by rw [ht,ht,hc])
    exact ⟨l,fun w => (hl w).trans (ht w)⟩

end Direct
end FracDenom
