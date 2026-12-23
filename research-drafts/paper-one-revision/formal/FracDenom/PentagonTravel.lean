/-
By changing one site at a time we can prescribe the list
at zero. A rule invariant under such changes travels with it.
-/
import FracDenom.PentagonRule

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}
variable {U : Site → ListAt a → Prop} {f : Slot a ≃ Name a} {q : Color}
variable {P : (Site → ListAt a) → Prop}

def Stable (P : (Site → ListAt a) → Prop) :=
  ∀ ⦃B C⦄, Proper B → Proper C → (∀ i j, i ≠ j → B i = C i ∨ B j = C j) → (P B ↔ P C)

theorem Stable.time (h : Stable P) (σ : Equiv.Perm (Name a)) (r : ℕ) :
    P (panel σ 0) = P (panel σ r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply ih.trans
    apply propext
    apply h (proper_panel _ _) (proper_panel _ _)
    intro i j hij
    by_cases he : i = -(2*(r:Site))-1
    · exact Or.inr (panel_step _ _ (he ▸ Ne.symm hij))
    exact Or.inl (panel_step _ _ he)

theorem Stable.order (h : Stable P) (ha : 0 < a) (σ : Equiv.Perm (Name a)) :
    P (panel 1 0) = P (panel σ 0) := by
  refine exchange.all (P := fun τ => P (panel τ 0)) (exchange.five ?_) 1 σ
  intro x τ
  dsimp only
  rw [h.time τ x.val,h.time (τ * Equiv.swap x (x+5)) x.val]
  apply propext
  apply h (proper_panel _ _) (proper_panel _ _)
  intro i j hij
  by_cases hi : i ∈ diff (stage a x.val x) (stage a x.val (x+5))
  · refine Or.inr (swap_eq _ _ _ _ ?_)
    exact fun hj => hij (card_le_one_iff.mp (near_swap ha x) hi hj)
  exact Or.inl (swap_eq _ _ _ _ hi)

theorem triangle (X : ListAt 0) : ∃ z, panel (1 : Equiv.Perm (Name 0)) z 0 = X := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (show X.val.card = 1 from X.property)
  let z := 10*x.val
  have he : (z:Name 0) = x := by
    rw [show z = 10*x.val by rfl,Nat.cast_mul,ZMod.natCast_zmod_val,
      show ((10:ℕ):Name 0) = 1 by decide,one_mul]
  have hz : (z:Site) = 0 := by
    rw [show z = 10*x.val by rfl,Nat.cast_mul,show ((10:ℕ):Site) = 0 by decide,zero_mul]
  have hv : x ∈ (panel (1 : Equiv.Perm (Name 0)) z 0).val := by
    apply (reads 1 z 0 x).mpr
    rw [current (by simp [he]),hz]
    simp [sees]
  refine ⟨z,Subtype.ext (eq_of_subset_of_card_le ?_ ?_).symm⟩
  · rwa [hx,singleton_subset_iff]
  exact ((panel (1 : Equiv.Perm (Name 0)) z 0).property.trans X.property.symm).le

theorem Stable.prescribe (h : Stable P) (hr : P (panel 1 r)) (X : ListAt a) :
    ∃ B, Proper B ∧ B 0 = X ∧ P B := by
  have hp := (h.time 1 r).mpr hr
  cases a with
  | zero =>
    obtain ⟨z,hz⟩ := triangle X
    exact ⟨_,proper_panel 1 z,hz,(h.time 1 z).mp hp⟩
  | succ a =>
    obtain ⟨σ,hσ⟩ := relabel
      ((panel (1 : Equiv.Perm (Name (a+1))) 0 0).property.trans X.property.symm)
    exact ⟨_,proper_panel σ 0,panel_match _ _ _ X hσ,(h.order (by omega) σ).mp hp⟩

end FracDenom.Pentagon
