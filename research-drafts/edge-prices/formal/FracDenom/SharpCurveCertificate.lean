/-
A linear certificate for each color class. The two marks are charged once in total.
-/
import FracDenom.SharpCurveClasses

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]


theorem certificate (p : Optimal G w) (q : Optimal H z)
    (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k) (e : k ≤ r)
    (h : Free (graph G H) P) :
    (r-k)*(mass w (X P) + mass w (Y P) + bit (P c)) +
      2*mass (tensor w z) (Z P) + (r+k)*bit (P a ∨ P b) ≤ 2*r := by
  by_cases t : P a ∨ P b ∨ P c
  · have b1 := mul_le_mul_of_nonneg_left (marked_side h p.toWeight t) (sub_nonneg.mpr e)
    have b2 : bit (P a ∨ P b) ≤ 1 := by unfold bit; split <;> norm_num
    have b3 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ r+k by
      rw [← g,← l]
      exact add_nonneg (sign_value _) (sign_value _))
    rw [empty_mass _ (exclude_keys h t)]
    linarith only [b1,b3]
  have u := reserve p q (by rwa [g,l]) (both_free h) (product_free h) (both_fit h)
  rw [g,l] at u
  have s : mass w (X P) + mass w (Y P) ≤ 2*mass w (either P) := by
    rw [two_mul]
    exact add_le_add (mono p.nonneg fun _ v => Or.inl v) (mono p.nonneg fun _ v => Or.inr v)
  simp only [bit,show ¬ P c by tauto,show ¬(P a ∨ P b) by tauto,↓reduceIte]
  linarith only [u,mul_le_mul_of_nonneg_left s (sub_nonneg.mpr e)]

end FracDenom.SharpCurve
