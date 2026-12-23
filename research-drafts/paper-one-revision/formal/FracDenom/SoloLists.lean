/-
Once fold one has a spare and all even folds have all overlaps,
one spare permits every pair of named lists at every fold.
-/
import FracDenom.SoloGraph

open Finset SimpleGraph
namespace FracDenom.Solo
open Guard (Runs)

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {x y u v : V} {s z q d g : ℕ} {c : Bool}

theorem even_entry (ho : q%2 = 1) (hs : s%2 = 0) (hz : z ≤ s) :
    Table q c s z := ⟨hz,Or.inl hs,by omega⟩

theorem unrestricted (ho : q%2 = 1) (h : Runs G x y (Table q c) 1 d g) (Q : ℕ) :
    Runs G x y (Table q c) Q d g := by
  refine ⟨h.distinct,h.missing,h.connected,h.degree,h.wide,h.lower,h.tight,?_⟩
  intro s hs _ z hz
  by_cases he : s%2 = 0
  · exact pairCount.pad ((h.tight s z).mpr (even_entry ho he hz)) (by omega)
  have h₁ := (h.tight (s-1) (z-1)).mpr (even_entry ho (by omega) (by omega))
  have h₂ := h.spare 1 one_pos le_rfl (min z 1) (min_le_right ..)
  have he' := pairCount.add h₁ h₂
  rwa [Nat.sub_add_cancel hs,show 3*(s-1)+(3*1+1) = 3*s+1 by omega,
    show z-1+min z 1 = z by omega] at he'

namespace Edits

variable (h : Edits G H x y u v q d g)
include h

theorem named [Fintype Ω] [DecidableEq Ω] {A B : Finset Ω}
    (hs : 0 < s) (ha : A.card = s) (hb : B.card = s) :
    (PairSets G x y s A B ↔ 3*s ≤ Fintype.card Ω ∧
      (Fintype.card Ω = 3*s → s%2 = 0 ∨ q ≤ s)) ∧
    (PairSets H x y s A B ↔ PairSets G x y s A B ∧
      ¬ (s = q ∧ Fintype.card Ω = 3*s ∧ Disjoint A B)) := by
  have hz : (A ∩ B).card ≤ s := (card_le_card inter_subset_left).trans_eq ha
  have he : 0 < (A ∩ B).card ↔ ¬ Disjoint A B := by
    rw [disjoint_iff_inter_eq_empty,← card_eq_zero]; omega
  rw [(unrestricted h.odd h.first s).named hs le_rfl ha hb,
    (unrestricted h.odd h.second s).named hs le_rfl ha hb]
  simp only [Table,hz,he]
  tauto

theorem counts (s z : ℕ) :
    (pairCount G x y s (3*s) z ↔ z ≤ s ∧ (s%2 = 0 ∨ q ≤ s)) ∧
    (pairCount H x y s (3*s) z ↔ pairCount G x y s (3*s) z ∧ ¬ (s = q ∧ z = 0)) := by
  rw [h.first.tight,h.second.tight]
  simp only [Table]
  grind

end Edits
end FracDenom.Solo
