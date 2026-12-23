/-
A reduced step supplies a supporting line for all of the record points.
-/
import FracDenom.StepCountReduce

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Direction.bound (h : Direction d a r j c) (hd : 0 < d) (ht : 0 < t) :
    ∃ n, 0 < n ∧ j*t + r*err d a t = d*n := by
  obtain ⟨k,hk⟩ := hit hd a t
  have he := congrArg (r * ·) hk
  rw [mul_add,← mul_assoc,mul_comm r,h.eq,add_mul,mul_left_comm r d] at he
  have hh : j*t + r*err d a t = d*(r*k-c*t) := by
    rw [Nat.mul_sub,← mul_assoc d c,mul_comm d c]
    omega
  exact ⟨r*k-c*t,Nat.pos_of_ne_zero (fun e => by
    rw [e,mul_zero] at hh
    have := Nat.mul_pos h.drop ht
    omega),hh⟩

theorem Direction.identity (h : Direction d a r j c) (t b : ℕ) :
    r*(a*t+b)+d = d*(c*t+1)+(j*t+r*b) := by
  rw [mul_add,← mul_assoc,mul_comm r,h.eq]
  ring

theorem Direction.line (h : Direction d a r j c) (ht : 0 < t) (hb : j*t+r*b = d)
    (hk : c*t+1 = r*k) : Good d a t ∧ err d a t = b := by
  have hr := h.up.trans h.under
  have hj := Nat.le_mul_of_pos_left t h.drop
  have hq := Nat.le_mul_of_pos_left b hr
  have hd : b < d := by omega
  have he : a*t+b = d*k := by
    apply Nat.eq_of_mul_eq_mul_left hr
    have hu := h.identity t b
    rw [hk,hb,mul_left_comm d r] at hu
    omega
  have hx := err_eq hd he
  refine ⟨⟨ht,by omega,?_,?_⟩,hx⟩
  · rw [hx]
    apply lt_of_mul_lt_mul_left _ hr.le
    rw [mul_comm r a,h.eq]
    have := Nat.le_mul_of_pos_left d h.up
    omega
  intro i hi hl
  obtain ⟨n,hn,hu⟩ := h.bound (by omega) hi
  have := Nat.mul_lt_mul_of_pos_left hl h.drop
  have := Nat.le_mul_of_pos_right d hn
  rw [hx]
  exact lt_of_mul_lt_mul_left (by omega : r*b < r*err d a i) hr.le

end FracDenom.StepCount
