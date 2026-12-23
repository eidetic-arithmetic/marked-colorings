/-
The first positive lattice point and the progression that follows it.
-/
import FracDenom.StepCountLine

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


structure Run (d a r j c u m l : ℕ) extends Direction d a r j c where
  short : r*j < d
  start : 0 < u
  early : u < r
  aligned : r ∣ c*u+1
  endval : l < j
  length : d = j*u + r*(m*j+l)

theorem Direction.run (h : Direction d a r j c) (hs : r*j < d) :
    ∃ u m l, Run d a r j c u m l := by
  obtain ⟨u,k,hu,hr,hk⟩ := h.first
  have hl : j*u < d := (Nat.mul_lt_mul_of_pos_left hr h.drop).trans (by rwa [mul_comm])
  have he := h.identity u 0
  rw [hk,mul_zero,add_zero,add_zero,mul_left_comm d r] at he
  let b := d*k-a*u
  have hb : d = j*u+r*b := by unfold b; rw [Nat.mul_sub]; omega
  refine ⟨u,b/j,b%j,h,hs,hu,hr,⟨_,hk⟩,Nat.mod_lt _ h.drop,?_⟩
  rwa [mul_comm (b/j),Nat.div_add_mod]

theorem Run.point (h : Run d a r j c u m l) (hi : i ≤ m) :
    Good d a (u+i*r) ∧ err d a (u+i*r) = (m-i)*j+l := by
  have hg := h.start
  apply h.toDirection.line (by omega) _ (k := (c*u+1)/r+c*i)
  · rw [mul_add r _ (c*i),Nat.mul_div_cancel' h.aligned]
    ring
  rw [h.length]
  conv_rhs =>
    rw [show m = m-i+i by omega]
  ring

theorem Run.head (h : Run d a r j c u m l) : Good d a u ∧ err d a u = m*j+l := by
  simpa using h.point (Nat.zero_le _)

theorem Run.tail (h : Run d a r j c u m l) :
    Good d a (u+m*r) ∧ err d a (u+m*r) = l := by simpa using h.point le_rfl

theorem Direction.congr (h : Direction d a r j c) (hd : 0 < d)
    (ht : j*t+r*err d a t = d) : r ∣ c*t+1 := by
  obtain ⟨k,hk⟩ := hit hd a t
  have he := h.identity t (err d a t)
  rw [hk,ht,mul_left_comm r] at he
  exact ⟨k,Nat.eq_of_mul_eq_mul_left hd (by omega)⟩

end FracDenom.StepCount
