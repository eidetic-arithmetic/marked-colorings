/-
Eligible indices have separation two and their errors occupy the lower half of a period.
-/
import FracDenom.StepCountErrors

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Slope.first_value (v : Slope d a) : err d a 1 = d-a :=
  err_eq (by have := v.pos; have := v.lt; omega) (k := 1) (by have := v.lt; omega)

theorem Good.half (h : Good d a t) (v : Slope d a) : 2*err d a t < d := by
  have he : err d a t ≤ d-a := by
    rw [← v.first_value]
    rcases Nat.eq_or_lt_of_le (show 1 ≤ t from h.pos) with hx|hx
    · rw [← hx]
    exact (h.record 1 Nat.one_pos hx).le
  have := h.low
  have := v.lt
  omega

theorem Good.rise (h : Good d a t) (v : Slope d a) : d < a*(t+1) := by
  obtain ⟨n,hn⟩ := hit v.den a t
  have hp := Nat.mul_pos v.pos h.pos
  have hh : 0 < n := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at hn; omega)
  have := Nat.le_mul_of_pos_right d hh
  have := h.low
  rw [Nat.mul_succ]
  omega

theorem Good.gap (hs : Good d a s) (ht : Good d a t) (v : Slope d a) (he : s < t) :
    s+2 ≤ t := by
  by_contra! h
  obtain ⟨n,hn⟩ := hit v.den a s
  have := hs.low
  have hl := v.lt
  have hh : err d a t = d+err d a s-a := by
    apply err_eq (by omega) (k := n+1)
    rw [show t = s+1 by omega,Nat.mul_succ,Nat.mul_succ]
    omega
  have := ht.record _ hs.pos he
  omega

theorem Good.short (hs : Good d a s) (ht : Good d a t) (v : Slope d a) (he : s < t) :
    ∃ c, 0 < c ∧ c < t-s ∧ a*(t-s) = c*d+(err d a s-err d a t) := by
  have hl := ht.record _ hs.pos he
  obtain ⟨n,hn⟩ := hit v.den a s
  obtain ⟨m,hm⟩ := hit v.den a t
  have ho := hs.low
  have hm' := Nat.le_mul_of_pos_right a (show 0 < t-s by omega)
  have hv : a*(t-s) = (m-n)*d+(err d a s-err d a t) := by
    rw [Nat.mul_sub,mul_comm _ d,Nat.mul_sub]
    rw [Nat.mul_sub] at hm'
    omega
  refine ⟨m-n,?_,?_,hv⟩
  · exact Nat.pos_of_ne_zero (fun e => by rw [e,zero_mul] at hv; omega)
  by_contra! hy
  have hw := Nat.mul_le_mul_right d hy
  have hu := Nat.mul_lt_mul_of_pos_right v.lt (show 0 < t-s by omega)
  rw [mul_comm _ d] at hw
  omega

end FracDenom.StepCount
