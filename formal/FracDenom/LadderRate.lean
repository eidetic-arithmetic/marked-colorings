/-
A uniform estimate with the girth parameter allowed to vary.
Keep the rounding in the input order explicit.
-/
import FracDenom.LadderOutput

namespace FracDenom.Ladder
open PlanarSuperexpEndToEnd
variable {N D : ℕ}

def initial (D N : ℕ) := N / order D - 1
def onset (D : ℕ) := order D*((4*C_walsh)^2+1)
noncomputable def rate (D N : ℕ) : ℝ :=
  (initial D N:ℝ)*Real.log (initial D N)/(8*C_walsh)

theorem dimensions (hN : onset D ≤ N) :
    (4*C_walsh)^2 ≤ initial D N ∧ order D * (initial D N+1) ≤ N ∧
      N ≤ 2*initial D N*order D := by
  have hm : 0 < order D := by unfold order; positivity
  unfold onset at hN
  rw [mul_comm] at hN
  have hl := (Nat.le_div_iff_mul_le hm).mpr hN
  have hc : 2 ≤ C_walsh := by unfold C_walsh; norm_num
  have hh : 2 ≤ (4*C_walsh)^2 := by nlinarith
  unfold initial
  refine ⟨by omega,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hm).mp (by omega)
  · have he : N < (N / order D+1)*order D := (Nat.div_lt_iff_lt_mul hm).mp (by omega)
    exact he.le.trans (Nat.mul_le_mul_right _ (by omega))

theorem uniform (hN : onset D ≤ N) :
    (N:ℝ)/order D * Real.log ((N:ℝ)/order D) / (32*C_walsh) ≤ rate D N := by
  obtain ⟨hm,hl,hu⟩ := dimensions hN
  let m := initial D N
  have hc : 2 ≤ C_walsh := by unfold C_walsh; norm_num
  have hc' : (0:ℝ) < C_walsh := by exact_mod_cast (show 0 < C_walsh by omega)
  have hh : 2 ≤ (4*C_walsh)^2 := by nlinarith
  have hp : (0:ℝ) < order D := by unfold order; positivity
  have hn : (1:ℝ) ≤ (N:ℝ)/order D := by
    rw [le_div_iff₀ hp,one_mul]
    exact_mod_cast (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hl
  have h₁ : (N:ℝ)/order D ≤ 2*m := (div_le_iff₀ hp).mpr (by exact_mod_cast hu)
  have h₂ : Real.log ((N:ℝ)/order D) ≤ 2*Real.log m := by
    have hg : (2:ℝ) ≤ m := by exact_mod_cast hh.trans hm
    have he := Real.log_le_log (show (0:ℝ) < (N:ℝ)/order D by linarith)
      (h₁.trans (show 2*(m:ℝ) ≤ (m:ℝ)^2 by nlinarith))
    rwa [Real.log_pow] at he
  have he := mul_le_mul h₁ h₂ (Real.log_nonneg hn) (by positivity)
  refine (div_le_div_of_nonneg_right he (by positivity : (0:ℝ) ≤ 32*C_walsh)).trans_eq ?_
  unfold rate
  unfold m
  ring

end FracDenom.Ladder
