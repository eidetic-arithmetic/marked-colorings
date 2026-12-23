/-
Equal sized lists can be matched with one distinguished
letter carried to a prescribed place.
-/
import FracDenom.PentagonSpread

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}

variable [Fintype Ω] [DecidableEq Ω] {A D : Finset Ω}

theorem relabel (he : A.card = D.card) :
    ∃ σ : Equiv.Perm Ω, ∀ x, σ x ∈ D ↔ x ∈ A := by
  let p := fun x => x ∈ A
  let u := fun x => x ∈ D
  let l : Subtype p ≃ Subtype u := equivOfCardEq he
  have hh : Fintype.card {x // ¬p x} = Fintype.card {x // ¬u x} := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_compl,Fintype.card_congr l]
  let k := Fintype.equivOfCardEq hh
  refine ⟨(Equiv.sumCompl p).symm.trans
    ((Equiv.sumCongr l k).trans (Equiv.sumCompl u)),fun x => ?_⟩
  obtain ⟨b|b,rfl⟩ := (Equiv.sumCompl p).surjective x
  · rw [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,Equiv.sumCongr_apply,
      Sum.map_inl,Equiv.sumCompl_apply_inl]
    exact iff_of_true (l b).property b.property
  rw [Equiv.trans_apply,Equiv.symm_apply_apply,Equiv.trans_apply,Equiv.sumCongr_apply,
    Sum.map_inr,Equiv.sumCompl_apply_inr]
  exact iff_of_false (k b).property b.property

theorem marked_relabel (he : A.card = D.card) {b v : Ω} (hb : b ∈ A) (hv : v ∈ D) :
    ∃ σ : Equiv.Perm Ω, σ b = v ∧ ∀ x, σ x ∈ D ↔ x ∈ A := by
  obtain ⟨σ,hσ⟩ := relabel he
  refine ⟨Equiv.swap (σ b) v * σ,Equiv.swap_apply_left _ _,fun x => ?_⟩
  have hh := (hσ b).mpr hb
  rw [Equiv.Perm.mul_apply,← hσ,Equiv.swap_apply_def]
  split_ifs with h k
  · rw [h]; exact iff_of_true hv hh
  · rw [k]; exact iff_of_true hh hv
  rfl

theorem fill (Q : Finset Ω) (h : A.card ≤ Q.card) :
    ∃ σ : Equiv.Perm Ω, ∀ x ∈ A, σ x ∈ Q := by
  obtain ⟨D,hd,he⟩ := exists_subset_card_eq h
  obtain ⟨σ,hσ⟩ := relabel he.symm
  exact ⟨σ,fun x hx => hd ((hσ x).mpr hx)⟩

end FracDenom.Pentagon
