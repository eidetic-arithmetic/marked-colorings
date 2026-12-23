/-
Every constant additive triple and every specified exceptional pattern is realized.
-/
import FracDenom.MajorityRaise

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {U : I → Finset Ω} {W : I → I → I → Finset Ω}
variable {x y z a b i j k : I} {t : ℕ} {σ : Equiv.Perm I}

variable {f g h : Equiv.Perm I → ℕ}

theorem Model.more (p : Model t f g h) (n : ℕ) :
    Model (t+n) (fun σ => f σ+n) g h := by
  induction n with
  | zero => exact p
  | succ n ih => exact ih.raise

theorem Model.three (p : Model t f g h) (r s u : ℕ) : Model (t+r+s+u)
    (fun σ => f σ+r) (fun σ => g σ+s) (fun σ => h σ+u) :=
  ((((p.more r).rot.more s).rot.more u).rot)

theorem model_zero (hc : 3 ≤ Fintype.card I) :
    Model (I := I) 0 (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  let T := Fin (Fintype.card I - 2)
  let W := fun _ _ _ : I => (∅ : Finset T)
  have p : Cube 0 W := by
    refine ⟨hc,?_,fun _ _ _ => rfl,fun _ _ _ _ _ _ _ _ _ => ?_⟩
    · simp only [T,Fintype.card_fin,mul_zero]; omega
    simp [W]
  have h (σ : Equiv.Perm I) : weight W σ = 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
    have he : echoes (fun j => W i j (σ j)) = ∅ := by
      ext
      simp [echo_mem,W]
    apply Nat.eq_zero_of_le_zero
    refine Nat.sInf_le ?_
    exact ⟨i,card_eq_zero.mpr he⟩
  exact ⟨_,_,_,p,fun σ => ⟨h σ,h σ,h σ⟩⟩

theorem constant (hc : 3 ≤ Fintype.card I) (r s u : ℕ) :
    Model (I := I) (r+s+u) (fun _ => r) (fun _ => s) (fun _ => u) := by
  simpa only [zero_add] using (model_zero hc).three r s u

theorem exceptional (hc : 3 ≤ Fintype.card I) (r s u : ℕ) (y z : I) :
    Model (r+s+u+2) (fun σ => r + if σ y = z then 0 else 1)
      (fun _ => s+1) (fun _ => u+1) := by
  have h := (model_two hc y z).three r s u
  rw [show 2+r+s+u=r+s+u+2 by omega,add_comm 1 s,add_comm 1 u] at h
  simpa only [add_comm r] using h

end FracDenom.Majority
