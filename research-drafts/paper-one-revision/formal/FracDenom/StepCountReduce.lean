/-
Divide the step by the common divisor of its length and the integral increase of the ceiling.
-/
import FracDenom.StepCountShort

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


structure Direction (d a r j c : ℕ) : Prop where
  up : 0 < c
  under : c < r
  drop : 0 < j
  red : Nat.Coprime c r
  eq : a*r = c*d+j

theorem reduced_step (hc : 0 < c) (hr : c < r) (hj : 0 < j) (he : a*r = c*d+j) :
    ∃ x y z, Direction d a x y z ∧ x+2*y ≤ r+2*j := by
  let g := c.gcd r
  let z := c/g
  let x := r/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hc
  have hu : g*z = c := Nat.mul_div_cancel' (Nat.gcd_dvd_left c r)
  have hv : g*x = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right c r)
  have hz : 0 < z := Nat.pos_of_ne_zero (fun h => hc.ne' (hu.symm.trans (by rw [h,mul_zero])))
  have hx : z < x := lt_of_mul_lt_mul_left (by rw [hu,hv]; exact hr : g*z < g*x) hg.le
  have he' : g*(a*x) = g*(z*d)+j := by
    rw [mul_left_comm g a,hv,← mul_assoc g z,hu,he]
  let y := a*x-z*d
  have hw : g*y = j := by unfold y; rw [Nat.mul_sub]; omega
  have hy : 0 < y := Nat.pos_of_ne_zero (fun h => hj.ne' (hw.symm.trans (by rw [h,mul_zero])))
  have hs : a*x = z*d+y := Nat.eq_of_mul_eq_mul_left hg (by rw [mul_add,hw,he'])
  have hl := Nat.le_mul_of_pos_left y hg
  have ht := Nat.le_mul_of_pos_left x hg
  exact ⟨x,y,z,⟨hz,hx,hy,Nat.coprime_div_gcd_div_gcd hg,hs⟩,by omega⟩

theorem short_step (v : Slope d a) (w : Loose d a E) (hB : 0 < B) (he : d/B < E.card) :
    ∃ r j c, Direction d a r j c ∧ r+2*j < 2*B := by
  obtain ⟨s,t,hs,ht,hl,hk⟩ := close_points v w hB he
  obtain ⟨c,hc,hr,hu⟩ := hs.short ht v hl
  obtain ⟨r,j,x,hd,hj⟩ := reduced_step hc hr
    (Nat.sub_pos_of_lt (ht.record _ hs.pos hl)) hu
  exact ⟨r,j,x,hd,hj.trans_lt hk⟩

theorem Direction.first (h : Direction d a r j c) : ∃ u k, 0 < u ∧ u < r ∧ c*u+1 = r*k := by
  obtain ⟨i,l,hi,hl,he⟩ := Farey.invert (by have := h.up; have := h.under; omega : 1 < r) h.red
  have hk : l < c := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
    exact (Nat.lt_succ_self _).trans_le (by rw [Nat.succ_eq_add_one,← he,mul_comm i]; exact Nat.mul_le_mul_left _ hl.le)
  refine ⟨r-i,c-l,by omega,by omega,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,mul_comm c i,mul_comm r c,mul_comm r l]
  have := Nat.mul_lt_mul_of_pos_right hk (h.up.trans h.under)
  omega

end FracDenom.StepCount
