/-
Separate the names of the underlying letters. Replacing a by b in
one coordinate drops precisely the symbols reading that copy of a.
-/
import FracDenom.ProductStars

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I : Type} {p k : ℕ} {P : I → Layer p k} {i : I}
    {a b : Letter (P i)} {u v : Point P}

abbrev Name {I : Type} {p k : ℕ} (P : I → Layer p k) := Σ i, Letter (P i)

def shows (z : Name P) (v : Point P) := z.2 ∈ (v z.1).val

theorem Move.drops (e : Move i a b u v) (z : Name P) :
    shows z u ∧ ¬shows z v ↔ z = ⟨i,a⟩ := by
  constructor
  · rintro ⟨hu,hv⟩
    obtain ⟨j,c⟩ := z
    change c ∈ (u j).val at hu
    change c ∉ (v j).val at hv
    by_cases hj : j = i
    · subst j
      have hc : c = a := by
        by_contra h
        exact hv ((e.here.entry c).mpr (Or.inr ⟨h,hu⟩))
      rw [hc]
    rw [e.away j hj] at hu
    exact (hv hu).elim
  · rintro rfl
    exact ⟨e.here.old,e.here.lost⟩

variable (h : Ratio p k)
include h

theorem Layer.start (D : Layer p k) : Nonempty (Letter D) := by
  have := D.room h
  exact ⟨⟨0,by omega⟩⟩

theorem Layer.available (D : Layer p k) : Nonempty (State D) := by
  obtain ⟨A,_,ha⟩ := exists_subset_card_eq
    (show D.s ≤ (univ : Finset (Letter D)).card by
      rw [card_univ,Fintype.card_fin]
      have := D.room h
      omega)
  exact ⟨⟨A,ha⟩⟩

theorem exchange (he : a ≠ b) : ∃ u v, Move i a b u v := by
  classical
  have hl : (P i).s ≤ (univ.erase b).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    have := (P i).room h
    omega
  obtain ⟨A,ha,hb,hA⟩ := exists_subsuperset_card_eq (show {a} ⊆ univ.erase b by simp [he])
    (by rw [card_singleton]; exact (P i).pos) hl
  let u : Point P := Function.update (fun j => ((P j).available h).some)
    i (⟨A,hA⟩ : State (P i))
  have hu : (u i).val = A := by simp [u]
  exact ⟨u,Move.exists (by rw [hu]; exact ha (mem_singleton_self _))
    (by rw [hu]; exact fun e => (mem_erase.mp (hb e)).1 rfl)⟩

theorem other (D : Layer p k) (a : Letter D) : ∃ b, a ≠ b := by
  have hr : 1 < Fintype.card (Letter D) := by
    rw [Fintype.card_fin]; have := D.room h; have := D.pos; omega
  let _ := Fintype.one_lt_card_iff_nontrivial.mp hr
  obtain ⟨b,hb⟩ := exists_ne a
  exact ⟨b,hb.symm⟩

theorem separate_names {z w : Name P} (e : ∀ v, shows z v ↔ shows w v) : z = w := by
  obtain ⟨b,hb⟩ := other h (P z.1) z.2
  obtain ⟨u,v,hm⟩ := exchange h (i := z.1) hb
  apply Eq.symm
  apply (hm.drops w).mp
  rw [← e,← e]
  exact (hm.drops z).mpr rfl

end FracDenom.Palettes
