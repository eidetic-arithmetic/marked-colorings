/-
Split five at any prescribed fold. A modular inverse makes
one of the two ratios a Farey neighbor of a lower ratio at
the common period k.
-/
import FracDenom.WindowsProtect

namespace FracDenom.Farey
open Rings

variable {j p k n t m q : ℕ}

theorem invert (ht : 1 < t) (hc : Nat.Coprime k t) :
    ∃ j q, 0 < j ∧ j < t ∧ j*k = q*t+1 := by
  have : NeZero t := ⟨by omega⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime k t).mpr hc
  let j := (↑u⁻¹ : ZMod t).val
  have he : j*k%t = 1 := by
    have hh : ((↑(j*k) : ZMod t)) = 1 := by
      rw [Nat.cast_mul,← hu]
      simp [j]
    have hv := congrArg ZMod.val hh
    rwa [ZMod.val_natCast,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt ht] at hv
  have hp : 0 < j := Nat.pos_of_ne_zero (fun e => by simp [e] at he)
  refine ⟨j,j*k/t,hp,ZMod.val_lt _,?_⟩
  rw [mul_comm (j*k/t),← he,add_comm]
  exact (Nat.mod_add_div ..).symm

theorem coprime (h : n*k = p*t+1) : Nat.Coprime n t := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.eq_one_of_dvd_one
  have ha := dvd_mul_of_dvd_left (Nat.gcd_dvd_left n t) k
  have hb := dvd_mul_of_dvd_right (Nat.gcd_dvd_right n t) p
  simpa [h] using Nat.dvd_sub ha hb

theorem complementary (hs : n+m = 5*t) (he : Nat.Coprime n t) : Nat.Coprime m t := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  have hm := Nat.gcd_dvd_left m t
  have hv := Nat.gcd_dvd_right m t
  have hl := dvd_mul_of_dvd_right hv 5
  rw [← hs] at hl
  have hn : m.gcd t ∣ n := by simpa using Nat.dvd_sub hl hm
  exact Nat.eq_one_of_dvd_one (he.gcd_eq_one ▸ Nat.dvd_gcd hn hv)

theorem split (ht : 1 < t) (hk : 2*t < k) (hc : Nat.Coprime k t) :
    ∃ p n m, Stars.Pair p k n t ∧ Ratio m t ∧ n+m = 5*t := by
  obtain ⟨j,q,hj,hl,he⟩ := invert ht hc
  let n := 2*t+j
  let m := 3*t-j
  let p := 2*k+q
  have hv : 2 ≤ q := by
    have hx := hk.trans_le (Nat.le_mul_of_pos_left k hj)
    by_contra! hu
    have := Nat.mul_le_mul_right t (show q ≤ 1 by omega)
    omega
  have hs : n+m = 5*t := by unfold n m; omega
  have hn : n*k = p*t+1 := by unfold n p; rw [add_mul,he]; ring
  have hw : 2*n < p := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ t by omega)
    have hx := Nat.mul_le_mul_left n (show 2*t+1 ≤ k from hk)
    rw [show n*(2*t+1)=2*n*t+n by ring] at hx
    have : 1 < n := by unfold n; omega
    omega
  have hp : 2*k+2 ≤ p := by unfold p; omega
  refine ⟨p,n,m,⟨⟨by omega,by omega,?_⟩,⟨by omega,by unfold n; omega,coprime hn⟩,
    hn,by omega,hp,hw⟩,⟨by omega,by unfold m; omega,complementary hs (coprime hn)⟩,hs⟩
  exact (coprime (show k*n = t*p+1 by rw [mul_comm k,mul_comm t,hn])).symm

end FracDenom.Farey
