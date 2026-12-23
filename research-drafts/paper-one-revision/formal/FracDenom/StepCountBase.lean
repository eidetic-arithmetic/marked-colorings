/-
The strict low points of the rounding error in one period.
-/
import FracDenom.OrbitClassify

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


structure Slope (d a : ℕ) : Prop where
  pos : 0 < a
  lt : a < d
  red : Nat.Coprime a d

theorem Slope.den (v : Slope d a) : 0 < d := v.pos.trans v.lt

theorem Slope.ratio (v : Slope d a) : Ratio (2*d+a) d := by
  refine ⟨v.den,by have := v.pos; omega,?_⟩
  apply Nat.Coprime.symm
  rw [mul_comm 2 d,Nat.coprime_mul_left_add_right]
  exact v.red.symm

theorem Slope.top (v : Slope d a) : 2*d+a < 3*d := by have := v.lt; omega

theorem of_ratio (v : Ratio n d) (h : n < 3*d) : ∃ a, Slope d a ∧ n = 2*d+a := by
  have := v.room
  have he : n = 2*d+(n-2*d) := by omega
  refine ⟨_,⟨by omega,by omega,?_⟩,he⟩
  have hv := v.reduced.symm
  rw [he,mul_comm 2 d,Nat.coprime_mul_left_add_right] at hv
  simpa only [mul_comm d 2] using hv.symm

def err (d a t : ℕ) := (d-a*t%d)%d

structure Good (d a t : ℕ) : Prop where
  pos : 0 < t
  le : t ≤ d
  low : err d a t < a
  record : ∀ i, 0 < i → i < t → err d a t < err d a i

def Loose (d a : ℕ) (E : Finset ℕ) := ∀ t ∈ E, Good d a t ∧ t < d

theorem err_lt (hd : 0 < d) (a t : ℕ) : err d a t < d := Nat.mod_lt _ hd

theorem hit (hd : 0 < d) (a t : ℕ) : ∃ k, a*t + err d a t = d*k := by
  have he := Nat.mod_lt (a*t) hd
  have hh := Nat.mod_add_div (a*t) d
  by_cases hv : a*t%d = 0
  · exact ⟨a*t/d,by rw [err,hv,tsub_zero,Nat.mod_self]; omega⟩
  refine ⟨a*t/d+1,?_⟩
  rw [err,Nat.mod_eq_of_lt (show d-a*t%d < d by omega),Nat.mul_succ]
  omega

theorem err_eq (hb : b < d) (he : a*t+b = d*k) : err d a t = b := by
  have hh : (a*t+b)%d = 0 := by rw [he,Nat.mul_mod_right]
  rw [Nat.add_mod,Nat.mod_eq_of_lt hb] at hh
  have := Nat.mod_lt (a*t) (by omega : 0 < d)
  unfold err
  by_cases h : a*t%d+b < d
  · rw [Nat.mod_eq_of_lt h] at hh
    rw [show a*t%d = 0 by omega,tsub_zero,Nat.mod_self]
    omega
  rw [Nat.mod_eq_sub_mod (by omega : d ≤ a*t%d+b)] at hh
  rw [Nat.mod_eq_of_lt (by omega)] at hh
  rw [show d-a*t%d = b by omega,Nat.mod_eq_of_lt hb]

end FracDenom.StepCount
