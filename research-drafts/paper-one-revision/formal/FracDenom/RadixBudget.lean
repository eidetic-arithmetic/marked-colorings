/-
Choose the largest affordable square of a power of two. Even
after padding, the girth is at least a fixed-base logarithm and the
logarithm of the forced denominator has order N log N.
-/
import FracDenom.RadixOrder
import FracDenom.GirthRise

open Finset SimpleGraph
namespace FracDenom.Radix

variable {C N n g h : ℕ}

theorem select (hc : 1 ≤ C) (hN : 16*C^2 ≤ N) :
    ∃ h n, 2^h * 2^h = n+1 ∧ 1 ≤ n ∧ C*(n+1) ≤ N ∧
      N ≤ (2^h)^4 ∧ N ≤ 2*(n+1)*(2*C) := by
  let h := Nat.log 4 (N/C)
  have hC : C ≤ N := (show C ≤ 16*C^2 by nlinarith).trans hN
  have hs := Nat.pow_log_le_self 4 (Nat.ne_of_gt (Nat.div_pos hC hc))
  have ht : N/C < 4^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hp : 2^h * 2^h = 4^h := by rw [← mul_pow]; norm_num
  have hlo : C*(4^h) ≤ N := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).mp hs
  have hhi : N ≤ 2*(4^h)*(2*C) := by
    apply ((Nat.div_lt_iff_lt_mul hc).mp ht).le.trans
    rw [pow_succ]
    exact le_of_eq (by ring)
  have hk : 4*C ≤ 4^h := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 4*C)
    exact (show 4*C*(4*C) ≤ N by convert hN using 1; ring).trans
      (hhi.trans_eq (by ring))
  have he : 4^h - 1 + 1 = 4^h := by omega
  refine ⟨h,4^h-1,hp.trans he.symm,by omega,by rwa [he],?_,by rwa [he]⟩
  have hl : N ≤ 4^h*(4^h) := hhi.trans ((show 2*(4^h)*(2*C) = 4^h*(4*C) by ring).trans_le
    (Nat.mul_le_mul_left _ hk))
  rw [← hp] at hl
  exact hl.trans_eq (by ring)

theorem money (hc : 1 ≤ C) (hN : 16*C^2 ≤ N) (hu : N ≤ 2*(n+1)*(2*C)) :
    (N:ℝ)*Real.log N ≤ (8:ℝ)*C*Real.log (scale n) := by
  have he : 4*(2*C)^2 ≤ N := by convert hN using 1; ring
  have hl := (Girth.resized hu (by positivity) he).2
  have ht : (↑(n+1:ℕ):ℝ)*Real.log (n+1:ℕ) ≤ Real.log (scale n) := by
    have hn : (0:ℝ) < ↑(n+1:ℕ)^(n+1) := by positivity
    have e := Real.log_le_log hn (show (↑(n+1:ℕ):ℝ)^(n+1) ≤ scale n by exact_mod_cast at_least n)
    rwa [Real.log_pow] at e
  apply hl.trans
  convert mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 8*C) using 1
  push_cast
  ring

def height (a N : ℕ) := Nat.log ((a+1)^4) N

theorem fits (a : ℕ) (hN : 0 < N) (hu : N ≤ (2^h)^4) :
    (a+1)^height a N ≤ 2^h := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [← pow_mul,mul_comm, pow_mul]
  exact (Nat.pow_log_le_self _ hN.ne').trans hu

end FracDenom.Radix
