/-
The price on the switched side has cross determinant one
with the price 8/3 on the open side.
-/
import FracDenom.HalfEnd

namespace FracDenom.Halves
open Excess

def num (t : ℕ) := 48*2^t-37
def den (t : ℕ) := 18*2^t-14

variable {t k d a e : ℕ} {Ω : Type} [DecidableEq Ω] [Fintype Ω]

theorem den_pos (t : ℕ) : 0 < den t := by
  unfold den
  have : 0 < (2:ℕ)^t := by positivity
  omega

theorem determinant (t : ℕ) : 3*num t = 8*den t+1 := by
  unfold den num
  have : 0 < (2:ℕ)^t := by positivity
  omega

theorem den_growth (t : ℕ) : 4*2^t ≤ den t ∧ den t ≤ 18*2^t := by
  unfold den
  have : 0 < (2:ℕ)^t := by positivity
  omega

theorem lower (h : num t*k ≤ den t*(2*k+d)) : 2*k ≤ 3*d := by
  have h₁ := Nat.mul_le_mul_left 3 h
  rw [← Nat.mul_assoc,determinant] at h₁
  have h₂ : den t*(2*k) ≤ den t*(3*d) := by
    nlinarith only [h₁]
  exact Nat.le_of_mul_le_mul_left h₂ (den_pos t)

theorem upper (t : ℕ) (h : k ≤ d) : num t*k ≤ den t*(2*k+d) := by
  have h₁ := determinant t
  have h₂ := den_pos t
  calc
    _ ≤ 3*den t*k := Nat.mul_le_mul_right _ (by omega)
    _ = den t*(3*k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

theorem price (hk : k = 3*a+e) (hd : d = 2*a+e) :
    num t*k ≤ den t*(2*k+d) ↔ a+5*e ≤ 2^t*(6*e) := by
  have h₁ : num t+37 = 48*2^t := by
    unfold num; have : 0 < (2:ℕ)^t := by positivity
    omega
  have h₂ : den t+14 = 18*2^t := by
    unfold den; have : 0 < (2:ℕ)^t := by positivity
    omega
  have h₃ : num t*k+2^t*(6*e) = den t*(2*k+d)+(a+5*e) := by
    rw [hk,hd]
    linear_combination (3*a+e)*h₁ - (8*a+3*e)*h₂
  omega

theorem test (hn : Fintype.card Ω = 2*k+d) (ht : 0 < t) (w : Bool) :
    solution Ω k d t w ↔ 2*k ≤ 3*d ∧ (w = true → num t*k ≤ den t*(2*k+d)) := by
  constructor
  · intro h
    have hl : 2*k ≤ 3*d := by
      obtain ⟨A,B,_,h,_,_⟩ := h
      exact low ht A B h
    refine ⟨hl,?_⟩
    rintro rfl
    rcases le_total k d with hw|hw
    · exact upper _ hw
    have hk : k = 3*(k-d)+(3*d-2*k) := by omega
    have hd : d = 2*(k-d)+(3*d-2*k) := by omega
    exact (price hk hd).mpr (required hk hd h)
  · rintro ⟨hl,hw⟩
    rcases le_total k d with he|he
    · exact generous hn he
    have hk : k = 3*(k-d)+(3*d-2*k) := by omega
    have hd : d = 2*(k-d)+(3*d-2*k) := by omega
    exact possible hn hk hd fun h => (price hk hd).mp (hw h)

theorem both (hn : Fintype.card Ω = 2*k+d) (ht : 0 < t) :
    (solution Ω k d t false ↔ 8*k ≤ 3*(2*k+d)) ∧
    (solution Ω k d t true ↔ num t*k ≤ den t*(2*k+d)) := by
  rw [test hn ht,test hn ht]
  simp only [Bool.false_eq_true,false_implies,and_true,true_implies]
  exact ⟨by omega,⟨And.right,fun h => ⟨lower h,h⟩⟩⟩

end FracDenom.Halves
