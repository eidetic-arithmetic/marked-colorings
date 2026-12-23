/-
Moving the panels and swapping names at a suitable time prescribes an arbitrary list at zero.
-/
import FracDenom.ClockRule

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}
variable {t w : Slot h a}

variable {P : (Site h → ListAt h a) → Prop}

structure Stable (P : (Site h → ListAt h a) → Prop) : Prop where
  wide : 3 ≤ h
  same : ∀ ⦃B C⦄, Proper B → Proper C →
    (∃ k : Site h, ∀ i : Site h, i ≠ k → i ≠ k+h → B i = C i) → (P B ↔ P C)

theorem Stable.time (v : Stable P) (σ : Equiv.Perm (Name h a)) (r : ℕ) :
    P (panel σ 0) = P (panel σ r) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    apply ih.trans
    exact propext (v.same (proper_panel v.wide _ _) (proper_panel v.wide _ _)
      ⟨_,fun _ hi _ => panel_step v.wide _ _ hi⟩)

theorem Stable.order (v : Stable P) (σ : Equiv.Perm (Name h a)) :
    P (panel 1 0) = P (panel σ 0) := by
  refine Pentagon.exchange.all (P := fun τ => P (panel τ 0))
    (generate (le_trans (by decide) v.wide) ?_) 1 σ
  intro x τ
  obtain ⟨z,j,hj⟩ := tame_time v.wide x
  dsimp only
  rw [v.time τ z,v.time (τ * Equiv.swap x (x+(period h:Name h a))) z]
  exact propext (v.same (proper_panel v.wide _ _) (proper_panel v.wide _ _)
    ⟨j,fun i hi hk => swap_eq v.wide _ _ _ _ (hj i hi hk)⟩)

theorem panel_match (hp : 3 ≤ h) (σ : Equiv.Perm (Name h a)) (z : ℕ) (i : Site h)
    (L : ListAt h a) (he : ∀ x, σ x ∈ L.val ↔ x ∈ (panel (1 : Equiv.Perm (Name h a)) z i).val) :
    panel σ z i = L := by
  apply Subtype.ext
  ext v
  obtain ⟨u,rfl⟩ := σ.surjective v
  rw [he,reads hp]
  exact (reads hp 1 _ _ _).symm

theorem Stable.prescribe (v : Stable P) (hr : P (panel 1 r)) (L : ListAt h a) :
    ∃ B, Proper B ∧ B 0 = L ∧ P B := by
  have hp := (v.time 1 r).mpr hr
  obtain ⟨σ,hσ⟩ := Pentagon.relabel
    ((panel (1 : Equiv.Perm (Name h a)) 0 0).property.trans L.property.symm)
  exact ⟨_,proper_panel v.wide σ 0,panel_match v.wide _ _ _ L hσ,(v.order σ).mp hp⟩

end FracDenom.OddPal
