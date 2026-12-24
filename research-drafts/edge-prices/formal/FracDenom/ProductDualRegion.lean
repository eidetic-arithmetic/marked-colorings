/-
The open region of vertex demands strictly covered below a given price.
-/
import FracDenom.Basic

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable [Fintype V] [DecidableEq V]


def Cheap (G : SimpleGraph V) (r : ℝ) (u : Finset V → ℝ) : Prop :=
  (∀ I, 0 ≤ u I) ∧ (∀ I : Finset V, ¬ G.IsIndepSet (I : Set V) → u I = 0) ∧
    ∑ I, u I < r

def region (G : SimpleGraph V) (r : ℝ) : Set (V → ℝ) :=
  {x | ∃ u, Cheap G r u ∧ ∀ v, x v < cov u v}

theorem is_open (G : SimpleGraph V) (r : ℝ) : IsOpen (region G r) := by
  have h : region G r = ⋃ u, ⋃ _ : Cheap G r u, ⋂ v, {x : V → ℝ | x v < cov u v} := by
    ext x
    simp only [region,Set.mem_ofPred_eq,Set.mem_iUnion,Set.mem_iInter,exists_prop]
  rw [h]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ =>
    isOpen_iInter_of_finite fun v => isOpen_lt (continuous_apply v) continuous_const

theorem convex (G : SimpleGraph V) (r : ℝ) : Convex ℝ (region G r) := by
  rintro x ⟨u,⟨hu,iu,lu⟩,p⟩ y ⟨v,⟨hv,iv,lv⟩,q⟩ a b ha hb h
  refine ⟨fun I => a*u I + b*v I,⟨?_,?_,?_⟩,?_⟩
  · exact fun I => add_nonneg (mul_nonneg ha (hu _)) (mul_nonneg hb (hv _))
  · intro I w
    simp [iu I w,iv I w]
  · rw [sum_add_distrib,← mul_sum,← mul_sum]
    rcases ha.eq_or_lt with e|e
    · subst a
      simpa [show b = 1 by linarith] using lv
    linarith [mul_lt_mul_of_pos_left lu e,mul_le_mul_of_nonneg_left lv.le hb,
      congrArg (fun t => t*r) h]
  intro i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cov,sum_add_distrib,← mul_sum]
  change a*x i+b*y i < a*cov u i + b*cov v i
  rcases ha.eq_or_lt with e|e
  · subst a
    simpa [show b = 1 by linarith] using q i
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (p i) e)
    (mul_le_mul_of_nonneg_left (q i).le hb)

theorem excludes (G : SimpleGraph V) : (1 : V → ℝ) ∉ region G (fracChromaticNumber G) := by
  rintro ⟨u,⟨p,e,l⟩,h⟩
  exact l.not_ge (fracChromaticNumber_le ⟨u,p,e,fun v => (h v).le⟩)

end FracDenom.ProductDual
