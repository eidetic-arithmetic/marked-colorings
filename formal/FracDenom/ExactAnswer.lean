/-
Linear observations can also be matched with an exact-coverage
constraint on the target.
-/
import FracDenom.Cleared

open Finset SimpleGraph
namespace FracDenom
open LPBasis
variable {V W I : Type} [Fintype V] [Fintype W] [DecidableEq W]

def ExactAnswer (H : SimpleGraph W) (c : ℝ) (u : I → Finset V → ℝ)
    (v : I → Finset W → ℝ) (x : Finset V → ℝ) : Prop :=
  ∃ g : FracColoring H, g.weight = c ∧ (∀ z, g.TightAt z) ∧ readout u x = readout v g.w

theorem ExactAnswer.mixtures (H : SimpleGraph W) (c : ℝ)
    (u : I → Finset V → ℝ) (v : I → Finset W → ℝ) :
    Mixtures (ExactAnswer H c u v) := by
  rintro x y ⟨f,hf,tf,ef⟩ ⟨g,hg,tg,eg⟩ a b ha hb he
  let m J := a*f.w J+b*g.w J
  have ht (w : W) : ∑ J ∈ univ.filter (fun J : Finset W => w ∈ J), m J = 1 := by
    unfold m
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      show _ = (1:ℝ) from tf w,show _ = (1:ℝ) from tg w,mul_one,mul_one,he]
  refine ⟨⟨m,fun J => add_nonneg (mul_nonneg ha (f.nonneg J)) (mul_nonneg hb (g.nonneg J)),
    fun J h => ?_,fun w => (ht w).ge⟩,?_,ht,?_⟩
  · simp [m,f.indep J h,g.indep J h]
  · change (∑ J, (a*f.w J+b*g.w J)) = c
    rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,
      show ∑ J, f.w J = c from hf,show ∑ J, g.w J = c from hg,← add_mul,he,one_mul]
  · funext i
    change readout u _ i = readout v (fun J => a*f.w J+b*g.w J) i
    rw [readout_mix,readout_mix,ef,eg]

variable [DecidableEq V] {G : SimpleGraph V} {p k : ℕ}

theorem exact_answer_at_weight (f : FracColoring G) (hk : 0 < k)
    (hf : f.weight = (p:ℝ)/k) (ht : ∀ x, f.TightAt x)
    (H : SimpleGraph W) (c : ℝ) (u : I → Finset V → ℝ) (v : I → Finset W → ℝ)
    (h : ∀ t, ∀ h' : 0 < k*t, t ≤ rayBound (Fintype.card V + 1) →
      ∀ g : Fold G (Fin (p*t)) (k*t), ExactAnswer H c u v (g.fractional h').w) :
    ExactAnswer H c u v f.w := by
  refine f.induction_at_weight hk hf (ExactAnswer.mixtures H c u v) ?_
  intro g hg _ t hp hb hc
  have he : ((k*t:ℕ):ℝ) * g.weight = (p*t:ℕ) := by
    rw [hg.same,hf,Nat.cast_mul,Nat.cast_mul]
    have : (0:ℝ) < k := by positivity
    field_simp
  obtain ⟨a,ha⟩ := cleared_fold (Nat.mul_pos hk hp) hc he (fun x => hg.tight x (ht x))
  rw [← ha]
  exact h _ _ hb a

end FracDenom
