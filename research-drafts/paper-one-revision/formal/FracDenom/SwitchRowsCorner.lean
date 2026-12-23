/-
When one member occupies the distinguished row, the exceptional test simplifies.
-/
import FracDenom.SwitchRowsPlace

open Finset
namespace FracDenom.SwitchRows

open TwoBlock
open scoped Classical
variable {V I : Type} {A B C D : I → V} {S T : Finset I}
variable {i j k l r s u v o : I} {x y z a b d : V} {σ τ : Equiv.Perm I}
variable {H K : (I → V) → (I → V) → Prop}

theorem corner_test (g : Split A C) (h : A r = a ∨ C r = a)
    (p : A j = b) (n : j ≠ r) (S : Finset I) :
    trial (fun A C => Test A C a b d r) A C S ↔
      Has (changeAt A C S) b ∧ (Has (changeAt A C S) a ∨ Has (changeAt A C S) d) := by
  have t : changeAt C A S r ≠ b := by
    subst b
    by_cases y : r ∈ S
    · rw [change_yes _ _ y]
      exact g.left.ne n.symm
    rw [change_no _ _ y]
    exact g.symm.gap _ _
  have w : changeAt C A S r = a ↔ ¬Has (changeAt A C S) a := by
    rcases h with u|u
    · rw [at_fixed g u,still g _ u,not_not]
    rw [from_fixed g u,gained g _ u]
  simp only [trial,Test,Both,t,w]
  tauto

theorem corner_inside (g : Split A C) (w : Law (fun A C => Test A C a b d r) A C)
    (h : A r = a) (p : A j = b) (q : A k = d) (jr : j ≠ r) (rk : r ≠ k)
    (jk : j ≠ k) : False := by
  have u := w rk
  simp only [corner_test g (.inl h) p jr,still g _ h,still g _ p,still g _ q] at u
  simp [rk,rk.symm,jr,jk] at u

theorem corner_right (g : Split A C) (w : Law (fun A C => Test A C a b d r) A C)
    (h : A r = a) (p : A j = b) (q : C k = d) (jr : j ≠ r) (rk : r ≠ k)
    (jk : j ≠ k) : False := by
  have u := w rk
  simp only [corner_test g (.inl h) p jr,still g _ h,still g _ p,gained g _ q] at u
  simp [rk,rk.symm,jr,jk] at u

theorem corner_left (g : Split A C) (w : Law (fun A C => Test A C a b d r) A C)
    (h : C r = a) (p : A j = b) (q : A k = d) (jr : j ≠ r) (rk : r ≠ k)
    (jk : j ≠ k) : False := by
  have u := w rk
  simp only [corner_test g (.inr h) p jr,gained g _ h,still g _ p,still g _ q] at u
  simp [rk,rk.symm,jr,jk] at u

end FracDenom.SwitchRows
