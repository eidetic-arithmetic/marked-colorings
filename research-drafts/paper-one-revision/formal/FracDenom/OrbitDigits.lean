/-
Two readings of one incidence. The positive quotient in one modulus is a bounded remainder index in the other.
-/
import FracDenom.OrbitLetters

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}


theorem lift_gap {u v : ℕ} (h : u < v) (e : (u:ZMod n) = v) :
    ∃ k : ℕ, 0 < k ∧ u+n*k = v := by
  have hv : (↑(v-u) : ZMod n) = 0 := by rw [Nat.cast_sub h.le,e,sub_self]
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff ..).mp hv
  exact ⟨k,by by_contra! hh; rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hk; omega,by omega⟩

theorem digit_le {w j t : ℕ} (hw : w < p.q) (ht : t < span p d)
    (he : d+p.q*j = w+p.n*(t+1)) : j ≤ p.m := by
  by_contra! hn
  have hv := Nat.mul_le_mul_left p.q hn
  rw [Nat.mul_succ] at hv
  have hp : t+1 ≤ p.h := by unfold span at ht; split at ht <;> omega
  have hl := Nat.mul_le_mul_left p.n hp
  rw [mul_comm p.n p.h,p.gap] at hl
  have hd : d = 0 := by omega
  rw [span,ite_eq_left hd] at ht
  have hs := Nat.mul_lt_mul_of_pos_left (show t+1 < p.h by omega)
    (show 0 < p.n by have := p.right.three; omega)
  rw [mul_comm p.n p.h,p.gap] at hs
  omega

theorem digit_size {w j u : ℕ} (hd : d < p.n) (hj : j ≤ p.m)
    (he : w+p.n*u = d+p.q*j) : u ≤ span p d := by
  have hv := Nat.mul_le_mul_left p.q hj
  have hh := p.gap
  rw [mul_comm p.h p.n] at hh
  have hl : u ≤ p.h := by
    by_contra! hn
    have ht := Nat.mul_le_mul_left p.n hn
    rw [Nat.mul_succ] at ht
    omega
  rw [span]
  split
  · have : u < p.h := by
      by_contra! hn
      have := Nat.mul_le_mul_left p.n hn
      omega
    omega
  exact hl

theorem digit (hd : d < p.n) {w : ℕ} (hw : w < p.q) :
    (∃ t : ℕ, t < span p d ∧ (d:Site p) = w + p.n*(t+1)) ↔
    ∃ j : ℕ, 0 < j ∧ j ≤ p.m ∧ (d:Color p) + p.q*j = w := by
  constructor
  · rintro ⟨t,ht,he⟩
    obtain ⟨j,hj,hv⟩ := lift_gap (n := p.q) (show d < w+p.n*(t+1) by
      rw [Nat.mul_succ]; omega) (by push_cast; exact he)
    refine ⟨j,hj,digit_le hw ht hv,?_⟩
    rw [← Nat.cast_mul,← Nat.cast_add,hv,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
      zero_mul,add_zero]
  rintro ⟨j,hj,hl,he⟩
  obtain ⟨u,hu,hv⟩ := lift_gap (n := p.n) (show w < d+p.q*j by
    have := Nat.le_mul_of_pos_right p.q hj; omega) (by push_cast; exact he.symm)
  refine ⟨u-1,by have := digit_size hd hl hv; omega,?_⟩
  have hh := congrArg (Nat.cast : ℕ → Site p) hv
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,
    zero_mul,add_zero] at hh
  rw [Nat.cast_sub hu,Nat.cast_one,sub_add_cancel,hh]

end FracDenom.Orbit
