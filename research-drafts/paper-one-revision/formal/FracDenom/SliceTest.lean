/-
Finite tests for real image inclusion at every rational weight and at
the optimum. Only the order of the source enters the grid-time bound.
-/
import FracDenom.ColorSlices
import FracDenom.ImageTest

open Finset SimpleGraph
namespace FracDenom
open LPBasis
noncomputable section
open Classical

variable {V W I : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {p k : ℕ} {c : ℝ}

omit [DecidableEq V] in
lemma readout_mix (u : I → Finset V → ℝ) (x y : Finset V → ℝ) (a b : ℝ) (i : I) :
    readout u (fun J => a*x J+b*y J) i = a*readout u x i+b*readout u y i := by
  simp only [readout,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

omit [DecidableEq V] in
theorem Answer.mixtures (H : SimpleGraph W) (c : ℝ)
    (u : I → Finset V → ℝ) (v : I → Finset W → ℝ) :
    Mixtures (Answer H c u v) := by
  rintro x y ⟨f,hf,ef⟩ ⟨g,hg,eg⟩ a b ha hb he
  refine ⟨⟨fun J => a*f.w J + b*g.w J,fun J => add_nonneg
    (mul_nonneg ha (f.nonneg J)) (mul_nonneg hb (g.nonneg J)),fun J h => ?_,fun w => ?_⟩,?_,?_⟩
  · simp [f.indep J h,g.indep J h]
  · rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact (show (1:ℝ) = a*1+b*1 by simpa using he.symm).trans_le
      (add_le_add (mul_le_mul_of_nonneg_left (f.cover w) ha) (mul_le_mul_of_nonneg_left (g.cover w) hb))
  · change (∑ J, (a*f.w J+b*g.w J)) = c
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      show ∑ J, f.w J = c from hf,show ∑ J, g.w J = c from hg,← add_mul,he,one_mul]
  · funext i
    change readout u _ i = readout v (fun J => a*f.w J+b*g.w J) i
    rw [readout_mix,readout_mix,ef,eg]

/-- At weight p/k, use only grid times q up to B_(N+1).
The normalized colorings in this finite test use at most N+1 classes. -/
theorem rational_image_test (G : SimpleGraph V) (H : SimpleGraph W)
    (p : ℕ) (hk : 0 < k) (c : ℝ) (u : I → Finset V → ℝ) (v : I → Finset W → ℝ) :
    (∀ f : FracColoring G, f.weight = (p:ℝ)/k → Answer H c u v f.w) ↔
    ∀ g : FracColoring G, g.weight = (p:ℝ)/k → (supp g.w).card ≤ Fintype.card V + 1 →
      ∀ q : ℕ, 0 < q → q ≤ rayBound (Fintype.card V + 1) → Clears (k*q) g.w →
      Answer H c u v g.w := by
  refine ⟨fun h g hg _ _ _ _ _ => h _ hg,fun h f hf => ?_⟩
  exact f.induction_at_weight hk hf (Answer.mixtures H c u v)
    (fun g e => h g (e.same.trans hf))

/-- At the minimum weight the total row is unnecessary. -/
theorem optimal_image_test (hv : Nonempty V) (G : SimpleGraph V) (H : SimpleGraph W)
    (c : ℝ) (u : I → Finset V → ℝ) (v : I → Finset W → ℝ) :
    (∀ f : FracColoring G, f.weight = fracChromaticNumber G → Answer H c u v f.w) ↔
    ∀ g : FracColoring G, g.weight = fracChromaticNumber G → (supp g.w).card ≤ Fintype.card V →
      ∀ q : ℕ, 0 < q → q ≤ rayBound (Fintype.card V) → Clears q g.w → Answer H c u v g.w := by
  refine ⟨fun h g hg _ _ _ _ _ => h _ hg,fun h f hf => ?_⟩
  exact f.induction_at_optimum hv hf (Answer.mixtures H c u v)
    (fun g e => h g (e.same.trans hf))

end
end FracDenom
