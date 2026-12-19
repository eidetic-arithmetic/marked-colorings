/-
Logarithmic scale after replacement. The factor four from
clearing the base price is absorbed in the upper transfer bound.
-/
import FracDenom.ThetaRatio
import FracDenom.PlanarSuperexpEndToEnd

open SimpleGraph
namespace FracDenom.Theta
open PlanarSuperexpEndToEnd

noncomputable def rate (N : ℕ) := (N:ℝ)*Real.log N / (384*C_walsh)
def onset := 12*((4*C_walsh)^2+1)

theorem dimensions {N : ℕ} (hN : onset ≤ N) :
    ∃ m, (4*C_walsh)^2 ≤ m ∧ 12*m+12 ≤ N ∧
    rate N ≤ (m:ℝ)*Real.log m / (8*C_walsh) := by
  have hc : 2 ≤ C_walsh := by unfold C_walsh; norm_num
  have hc' : 24 ≤ (4*C_walsh)^2 := by nlinarith
  let m := N/12-1
  have hm : (4*C_walsh)^2 ≤ m := by unfold m; unfold onset at hN; omega
  have h₁ : 12*m+12 ≤ N := by unfold m; omega
  have h₂ : N ≤ 24*m := by unfold m at *; omega
  have h₃ : N ≤ m^2 := by nlinarith
  refine ⟨m,hm,h₁,?_⟩
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h₄ : Real.log N ≤ 2*Real.log m := by
    have he : (N:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast h₃
    have hl := Real.log_le_log (show (0:ℝ) < N by linarith) he
    rwa [Real.log_pow] at hl
  have h₅ : (N:ℝ) ≤ 24*m := by exact_mod_cast h₂
  have hl := mul_le_mul h₅ h₄ (Real.log_nonneg hn) (by positivity)
  have hp : (0:ℝ) < C_walsh := by exact_mod_cast (show 0 < C_walsh by omega)
  unfold rate
  calc
    _ ≤ 24*m*(2*Real.log m)/(384*C_walsh) := div_le_div_of_nonneg_right hl (by positivity)
    _ = _ := by ring

theorem denominator {r x : ℝ} (hx : 0 < x-9/4) (hr : 4*(x-9/4) ≤ Real.exp (-r))
    (p : ℤ) (q : ℕ) (hq : 0 < q) (he : x = p/q) : r ≤ Real.log q := by
  have hh : 4*x = ((4*p:ℤ):ℝ)/q := by rw [he]; push_cast; ring
  have hu := denom_ge (b := 9) (ε := Real.exp (-r)) (x := 4*x)
    (by norm_num; linarith) (by norm_num; linarith) hq hh
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),one_mul] at hu
  exact (Real.le_log_iff_exp_le (by positivity)).mpr hu

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} {t : Slots V}

theorem transfer (ht : Assigned G t) {r : ℝ} (hl : 0 < fracChromaticNumber G - 3)
    (hu : fracChromaticNumber G - 3 ≤ Real.exp (-r)) :
    0 < fracChromaticNumber (net G t) - 9/4 ∧
      4*(fracChromaticNumber (net G t) - 9/4) ≤ Real.exp (-r) := by
  obtain ⟨ha,hb⟩ := excess ht hl.le (by ring)
  have h : 3*(fracChromaticNumber G-3)/(4*(4+(fracChromaticNumber G-3))) ≤
      (fracChromaticNumber G-3)/4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  exact ⟨lt_of_lt_of_le (by positivity) ha,by linarith⟩

end FracDenom.Theta
