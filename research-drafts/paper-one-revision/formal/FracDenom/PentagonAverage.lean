/-
Summing over namings equates the two displacements. Only
the individual steps need be aligned.
-/
import FracDenom.PentagonTest

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}
variable {x y : Name a}
variable {c d : Color} {e : Slot a ≃ Name a}
variable {σ τ : Equiv.Perm (Name a)}
variable {V : Site → ListAt a → Prop} {B C : Site → ListAt a} {r : ℕ}

noncomputable def short (V : Site → ListAt a → Prop) (e : Slot a ≃ Name a) (r : ℕ) :=
  fun z => follow V (fun i => patch e i (pick (r+z) i))

theorem average (V : Site → ListAt a → Prop) (r n : ℕ) :
    ∑ σ : Equiv.Perm (Name a), winding (long V σ r) n =
      ∑ e : Slot a ≃ Name a, winding (short V e r) n := by
  classical
  unfold winding
  rw [sum_comm,sum_comm (s := (univ : Finset (Slot a ≃ Name a)))]
  apply sum_congr rfl
  intro j _
  refine Fintype.sum_equiv
    (Equiv.equivCongr (place a (r+j)).symm (Equiv.refl (Name a))) _ _ ?_
  intro σ
  dsimp only [long,short]
  rw [← add_assoc,couple]
  rfl

theorem repeat_winding {f : ℕ → State} {n : ℕ} (h : Function.Periodic f n) (k : ℕ) :
    winding f (k*n) = k*winding f n := by
  induction k with
  | zero => simp [winding]
  | succ k ih =>
    have hh (j : ℕ) : f (k*n+j) = f j := by
      rw [add_comm]; exact h.nat_mul k j
    unfold winding at *
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp_rw [add_assoc (k*n),hh]

theorem base_alignment (z : ℕ) : place 0 z = place 0 0 := by
  ext u
  rcases u with c|⟨_,j⟩
  · simp [place_def,index]
  exact Fin.elim0 j

theorem Test.three (h : Test V) (hw : winding (long V 1 r) (5*size a) ≠ 0) :
    ∃ e : Slot a ≃ Name a, winding (short V e r) (3*(5*size a)) ≠ 0 := by
  have hu : winding (long V 1 r) (3*(5*size a)) ≠ 0 := by
    rw [repeat_winding (f := long V 1 r) (closed V 1 r)]
    exact mul_ne_zero (by decide) hw
  cases a with
  | zero =>
    refine ⟨place 0 0,?_⟩
    have he : long V 1 r = short V (place 0 0) r := by
      funext z
      dsimp only [long,short]
      unfold panel
      rw [base_alignment (r+z)]
      rfl
    rwa [he] at hu
  | succ a =>
    classical
    by_contra! hn
    have eq (σ : Equiv.Perm (Name (a+1))) :
        winding (long V σ r) (3*(5*size (a+1))) =
          winding (long V 1 r) (3*(5*size (a+1))) := by
      rw [repeat_winding (f := long V σ r) (closed V σ r),
        repeat_winding (f := long V 1 r) (closed V 1 r),h.permute (by omega) σ 1]
    have he := average V r (3*(5*size (a+1)))
    simp_rw [hn,eq] at he
    rw [sum_const,card_univ,nsmul_eq_mul,sum_const_zero] at he
    exact mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') hu he

end FracDenom.Pentagon
