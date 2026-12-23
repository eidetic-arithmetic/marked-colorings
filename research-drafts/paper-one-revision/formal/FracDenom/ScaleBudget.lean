/-
Turning a uniform size A D(q) into a family at every sufficiently
large vertex count. Two spare vertices allow exact padding.
-/
import FracDenom.ForcingScale
import FracDenom.ScaleArithmetic

namespace FracDenom
open Base3

theorem large_scale (A C N : ℕ) (ha : 8*A+1 ≤ C) (hN : (4*C)^2 ≤ N) :
    ∃ L : ℕ, 0 < L ∧ (A : ℝ) * forcingSize (L+1) + 2 ≤ N ∧
      (N : ℝ) * Real.log N / (8 * C) ≤ Real.log L := by
  have hc : 1 ≤ C := by omega
  have hn : 16*C ≤ N := by nlinarith
  obtain ⟨h,hl,hu⟩ := scale_aff C 0 N hc (by omega)
  simp only [add_zero] at hl hu
  let r := 2^h
  have hr : 2 ≤ r := by
    change N < 2*C*r at hu
    by_contra! he
    have := Nat.mul_le_mul_left (2*C) (show r ≤ 1 by omega)
    omega
  let L := r^(r-1)
  have hdet : (L+1)^2 ≤ (2*r)^(2*r) := by
    have he : L < r^r := Nat.pow_lt_pow_right hr (by omega)
    calc
      _ ≤ (r^r)^2 := Nat.pow_le_pow_left he 2
      _ = r^(2*r) := by rw [← pow_mul,mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have hd := forcingSize_lower (by omega) (by omega) hdet
  have hfit : (8*(A:ℝ)+1)*r ≤ N := by
    exact_mod_cast (Nat.mul_le_mul_right r ha).trans hl
  have hrr : (2:ℝ) ≤ r := by exact_mod_cast hr
  push_cast at hd
  refine ⟨L,pow_pos (by omega) _,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg A)]
  · simpa only [L,r,Nat.cast_pow,Nat.cast_ofNat] using log_predecessor hc hN hu

end FracDenom
