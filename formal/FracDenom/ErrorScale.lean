/-
How much complete freedom buys a fixed tolerance at every fold?
Increasing the radix by O(n+c) and a constant factor suffices.
-/
import FracDenom.LocalError

namespace FracDenom.Direct
open LPBasis Base3 WalshCircuit.DigitBank
variable {n c L k M : ℕ}

def errorScale (n c L : ℕ) := allowance n (window n c L)

lemma window_ge (n c d : ℕ) : d ≤ window n c d := Nat.le_mul_of_pos_left _ (by omega)

lemma errorScale_ge (n c L : ℕ) : L ≤ errorScale n c L := by
  have h : 0 < rayBound (n+1) := Nat.sqrt_pos.mpr (pow_pos (by omega) _)
  refine (window_ge n c L).trans ?_
  unfold errorScale allowance
  have := Nat.le_mul_of_pos_left (window n c L) (show 0 < n+1 by omega)
  exact (this.trans (Nat.le_add_left _ _)).trans (Nat.le_mul_of_pos_right _ h)

lemma allowance_mul (n c L : ℕ) (hk : 1 ≤ k) :
    allowance n (window n c (k*L)) ≤ k * errorScale n c L := by
  unfold allowance window errorScale
  unfold allowance window
  rw [← Nat.mul_assoc k]
  apply Nat.mul_le_mul_right
  have hh := Nat.le_mul_of_pos_left (2^n+n) hk
  nlinarith

private lemma pow_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : a^a ≤ b^b :=
  (Nat.pow_le_pow_left hab _).trans (Nat.pow_le_pow_right (ha.trans hab) hab)

lemma scale_lt (hm : 4 ≤ M) (hc : n+c+1 ≤ M) (hL : L < M^M) :
    errorScale n c L < (4*M)^(4*M) := by
  have hp : n+1 ≤ M := by omega
  have hs : rayBound (n+1) ≤ M^M := (Nat.sqrt_le_self _).trans (pow_mono (by omega) hp)
  have he : 2^(n+1) ≤ M^M :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hp)
  have ht : M ≤ M^M := Nat.le_pow (by omega)
  have ha : 2^n+n+(n+1)*window n c L ≤ 2^(n+1)*(n+c+1)*(L+1) := by
    have hn : n < 2^n := Nat.lt_two_pow_self
    have hb : 2^n+n ≤ 2^(n+1) := by rw [pow_succ]; omega
    have hd := Nat.mul_le_mul_right ((n+c+1)*L) (show n+1 ≤ 2^(n+1) by rw [pow_succ]; omega)
    have hl := Nat.le_mul_of_pos_right (2^(n+1)) (show 0 < n+c+1 by omega)
    unfold window
    rw [mul_add _ L,mul_one,mul_assoc]
    omega
  calc
    _ ≤ (M^M * M^M * M^M) * M^M := Nat.mul_le_mul
      (ha.trans (Nat.mul_le_mul (Nat.mul_le_mul he (hc.trans ht)) hL)) hs
    _ = M^(4*M) := by rw [pow_mul]; ring
    _ < _ := Nat.pow_lt_pow_left (by omega) (by omega)

theorem radix_errors (n c L : ℕ) :
    ∃ h, 4 ≤ r h ∧ errorScale n c L < (r h)^(r h) ∧
      (r h : ℝ) ≤ 8 * ((n:ℝ)+c+1) + 48 * forcingSize L := by
  obtain ⟨j,hj,hL,hD⟩ := radix_for L
  let m := n+c+1
  let i := Nat.log 2 m + 1
  let v := max i j
  let M := 2^v
  have hmi : m < 2^i := Nat.lt_pow_succ_log_self (by decide) m
  have hi : 2^i ≤ 2*m := by
    unfold i
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self _ (by unfold m; omega))
  have hmv : m ≤ M := hmi.le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hjv : r j ≤ M := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  have hmax : M ≤ 2*m + r j := by
    unfold M v
    rcases le_total i j with h|h
    · rw [max_eq_right h]; unfold r; omega
    · rw [max_eq_left h]; omega
  have hr : r (v+2) = 4*M := by unfold r M; rw [pow_add]; ring
  refine ⟨v+2,by omega,?_,?_⟩
  · rw [hr]; exact scale_lt (hj.trans hjv) hmv (hL.trans_le (pow_mono (by omega) hjv))
  · rw [hr]
    have hb : (M:ℝ) ≤ 2*((n:ℝ)+c+1) + r j := by exact_mod_cast hmax
    push_cast
    linarith

end FracDenom.Direct
