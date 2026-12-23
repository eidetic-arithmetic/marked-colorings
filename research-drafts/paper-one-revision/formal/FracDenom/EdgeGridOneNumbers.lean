/-
The only possible dimensions of the one-layer zero rectangle.
-/
import FracDenom.EdgeGridAvoid

open Finset
namespace FracDenom.EdgeGrid

variable {c P R m h d k L N z w : ℕ}

theorem one_numbers {n : ℕ} (hz : 3 ≤ z) (hw : 2 ≤ w) (hn : 2*n = z*(z-1))
    (a : m+2 ≤ z) (b : 2*m+2 ≤ z+w)
    (g : w*n ≤ m*max (3*w) (2*z+w-4)) :
    (z = 3 ∧ m = 1) ∨ (z = 4 ∧ m = 2) ∨ (w = 2 ∧ z = 2*m) := by
  have t : 2*n+z = z*z := by
    rw [hn,← mul_add_one,Nat.sub_add_cancel (show 1 ≤ z by omega)]
  by_cases k : z ≤ w+2
  · rw [max_eq_left (by omega),mul_comm 3 w,← mul_assoc,mul_comm m w,mul_assoc] at g
    have q := Nat.le_of_mul_le_mul_left g (show 0 < w by omega)
    have y : z ≤ 4 := by
      by_contra! r
      nlinarith [Nat.mul_le_mul (show 5 ≤ z by omega) (show 5 ≤ z by omega)]
    have u : z = 3 ∨ z = 4 := by omega
    rcases u with rfl|rfl <;> norm_num at t <;> omega
  rw [max_eq_right (by omega)] at g
  have f : 2*z+w-4+4 = 2*z+w := by omega
  have a1 := congrArg (w * ·) t
  have a2 := congrArg (m * ·) f
  have u : 2*w*n + 8*m ≤ 2*m*(2*z+w) := by linarith only [g,a2]
  have v : w = 2 := by
    by_contra! j
    have x : 4*z+w < z*z+4 := by
      have : 5 ≤ z := by omega
      nlinarith [Nat.mul_le_mul this (show 4 ≤ z by omega)]
    have y := Nat.mul_lt_mul_of_pos_left x (show 0 < w-2 by omega)
    have r := Nat.mul_le_mul_right (2*z+w-4) b
    have rw2 : (w-2)+2 = w := by omega
    have a3 := congrArg (fun n => n*(4*z+w)) rw2
    have a4 := congrArg (fun n => n*(z*z+4)) rw2
    have a5 := congrArg ((z+w) * ·) f
    linarith only [a1,y,r,g,a5,a3,a4,f]
  subst w
  have : z = 2*m := by
    by_contra! p
    have l := Nat.mul_le_mul_right (z-1) (show 2*m+1 ≤ z by omega)
    have l1 := congrArg (m * ·) (show z-1+1 = z by omega)
    linarith only [hz,l,l1,hn,u,show z-1+1 = z by omega]
  exact .inr (.inr ⟨rfl,this⟩)

end FracDenom.EdgeGrid
