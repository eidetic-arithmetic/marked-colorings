/-
One horizon works for every reduced target of denominator at most
that horizon. Even unit overlap admits a superexponentially small
positive rise. Exact orders, both sides of the threshold at three.
-/
import FracDenom.GridLower
import FracDenom.OddBound
import FracDenom.ScaleBudget

open SimpleGraph
namespace FracDenom.Rings
open Base3

variable {p k u v L N : ℕ} (h : Ratio p k)
include h

theorem budget_le (hv : v ≤ L) : budget p k v L + p ≤
    ((1800000000*(p*k):ℕ):ℝ) * forcingSize (L+1) := by
  have ha := forcingSize_mono hv
  have hb := forcingSize_mono (Nat.le_succ L)
  have hc := forcingSize_ge_one L
  have hp : (p:ℝ) ≤ p*(k:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right p h.den
  have hp' : (0:ℝ) ≤ p := by positivity
  unfold budget
  push_cast
  linarith [mul_le_mul_of_nonneg_left ha hp',mul_le_mul_of_nonneg_left hc hp',
    mul_le_mul_of_nonneg_right hp (show 0 ≤ forcingSize L by linarith),
    mul_le_mul_of_nonneg_left hb (show (0:ℝ) ≤ (p:ℝ)*k by positivity),
    mul_nonneg hp' (show 0 ≤ forcingSize L by linarith)]

theorem rational_rise (N : ℕ) (hN : (4*(15000000000*(p*k)))^2 ≤ N) :
    ∃ L : ℕ, N ≤ L ∧ k ≤ L ∧ 2 ≤ L ∧
      (N:ℝ)*Real.log N / (120000000000*(p:ℝ)*k) ≤ Real.log L ∧
      ∀ u v : ℕ, 0 < v → u ≤ v → u.Coprime v → v ≤ L →
        ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (a b : W),
          Fintype.card W = N ∧ Realization p k u v L G a b ∧
          fracChromaticNumber G = (p:ℝ)/k ∧
          (0 < u → Rise p k L (fracChromaticNumber (G ⊔ edge a b))) ∧
          (0 < u → ∀ c : ℤ, ∀ d : ℕ, 0 < d → fracChromaticNumber (G ⊔ edge a b) = c / d →
            L ≤ d) ∧
          (p < 3*k → ∀ x, ¬ TriangleAt (G ⊔ edge a b) x) ∧
          (p = 2*k+1 → ∀ x, ∀ w : (G ⊔ edge a b).Walk x x,
            ∀ m, w.length = 2*m+1 → k ≤ m) := by
  let C := 15000000000*(p*k)
  have hp := h.den.trans h.lt
  have hk := h.den
  have hm := Nat.le_mul_of_pos_left k hp
  have hc : 1 ≤ C := by unfold C; omega
  have hn : 8*C ≤ N := by
    change (4*C)^2 ≤ N at hN
    nlinarith
  obtain ⟨L,hl,hb,he⟩ := large_scale (1800000000*(p*k)) C N (by unfold C; omega) hN
  have hnl : N ≤ L := by
    have h₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have h₂ : 0 < (8:ℝ)*C := by positivity
    by_contra! h'
    have h₃ := Real.log_lt_log (show (0:ℝ) < L by positivity)
      (show (L:ℝ) < N by exact_mod_cast h')
    have h₄ : (8:ℝ)*C ≤ N := by exact_mod_cast hn
    exact h₃.not_ge (le_trans ((le_div_iff₀ h₂).mpr (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h₄ (Real.log_nonneg h₁))) he)
  have hl' : k ≤ L := by unfold C at hn; omega
  have hl'' : 2 ≤ L := by omega
  refine ⟨L,hnl,hl',hl'',?_,?_⟩
  · unfold C at he
    push_cast at he
    convert he using 2
    ring
  intro u v hv hu hr hv'
  obtain ⟨W,i,j,G,a,b,hW,e⟩ := interval_order h hv hu hr hl (N := N)
    ((budget_le h hv').trans (by linarith))
  have hz (hh : 0 < u) := e.veto hk hv hh hl e.distinct
  exact ⟨W,i,j,G,a,b,hW,e,e.chi hk hv,hz,fun hh _ _ => (hz hh).denominator hk hl,
    e.triangle_free hk hl'',fun ha _ w _ => e.odd hk hl' ha w⟩

end FracDenom.Rings
