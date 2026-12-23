/-
An additive size estimate for products and sums. The five
intervals have a uniform sharp order bound, independent of
the choice of the earlier first fold.
-/
import FracDenom.ParityOne

namespace FracDenom.Base3

theorem forcingSize_join (a b : ℕ) :
    forcingSize (a+b+a*b) ≤ forcingSize a + forcingSize b - 1 := by
  let x := Real.log ((a:ℝ)+1)
  let y := Real.log ((b:ℝ)+1)
  have hx : 0 ≤ x := Real.log_nonneg (by simp)
  have hy : 0 ≤ y := Real.log_nonneg (by simp)
  have hl : Real.log ((↑(a+b+a*b:ℕ):ℝ)+1) = x+y := by
    rw [show ((↑(a+b+a*b:ℕ):ℝ)+1) = ((a:ℝ)+1)*(b+1) by push_cast; ring,
      Real.log_mul (by positivity) (by positivity)]
  unfold forcingSize
  rw [hl,add_div]
  have h₁ : x/Real.log (2+(x+y)) ≤ x/Real.log (2+x) :=
    div_le_div_of_nonneg_left hx (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) (by linarith))
  have h₂ : y/Real.log (2+(x+y)) ≤ y/Real.log (2+y) :=
    div_le_div_of_nonneg_left hy (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) (by linarith))
  change 1+(x/_ + y/_) ≤ 1+x/Real.log (2+x) + (1+y/Real.log (2+y))-1
  linarith

theorem forcingSize_add (a b : ℕ) : forcingSize (a+b) ≤ forcingSize a + forcingSize b :=
  (forcingSize_mono (Nat.le_add_right _ _)).trans
    ((forcingSize_join a b).trans (sub_le_self _ one_pos.le))

theorem forcingSize_mul (a b : ℕ) : forcingSize (a*b) ≤ forcingSize a + forcingSize b :=
  (forcingSize_mono (Nat.le_add_left _ _)).trans
    ((forcingSize_join a b).trans (sub_le_self _ one_pos.le))

end FracDenom.Base3
namespace FracDenom.Parity
open Tray Base3 SimpleGraph

variable {q d N : ℕ}

theorem five_signal (hd : 0 < d) (hq : 0 < q) (hu : d ≤ q+1)
    (hn : 13000000000000 * forcingSize q ≤ (N:ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (x y : V),
      Fintype.card V = N ∧ Signal (coins d q) (rest d q) 90903 (girth N) G x y := by
  apply (five hd hq).signal (B := 3*q) hd first_rest
  · intro r hr
    change r ∈ four d q at hr
    simp [four] at hr
    omega
  · intro r hr
    change r ∈ ({q} : Finset ℕ) at hr
    rw [Finset.mem_singleton.mp hr]; omega
  · have h₁ : forcingSize (3*q) ≤ 3 * forcingSize q := by
      rw [show 3*q = q+q+q by omega]
      linarith [forcingSize_add q q,forcingSize_add (q+q) q]
    have h₂ := forcingSize_mono (show d ≤ 3*q by omega)
    have h₃ : (↑((five hd hq).cost*1+1*1:ℕ):ℝ) ≤ 6 := by
      exact_mod_cast (show (five hd hq).cost*1+1*1 ≤ 6 by have := five_cost hd hq; omega)
    have h₄ := mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans (forcingSize_ge_one (3*q)))
    unfold budgetN
    linarith [forcingSize_ge_one q]

end FracDenom.Parity
