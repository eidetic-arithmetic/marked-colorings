/-
The separating form is positive and bounded on every feasible coverage vector.
-/
import FracDenom.ProductDualRegion

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable [Fintype V] [DecidableEq V]

variable {f : StrongDual ℝ (V → ℝ)} {x : V → ℝ} {u : Finset V → ℝ}


structure Separator (G : SimpleGraph V) (r : ℝ) (f : StrongDual ℝ (V → ℝ)) : Prop where
  pos : 0 < r
  below : ∀ x ∈ region G r, f x < f 1

lemma sep (G : SimpleGraph V) (h : 0 < fracChromaticNumber G) :
    ∃ f, Separator G (fracChromaticNumber G) f := by
  obtain ⟨f,v⟩ := geometric_hahn_banach_open_point (convex G _) (is_open G _) (excludes G)
  exact ⟨f,h,v⟩

lemma Separator.zero (h : Separator G r f) : Cheap G r 0 :=
  ⟨by simp,by simp,by simpa using h.pos⟩

lemma Separator.positive (h : Separator G r f) : 0 < f 1 := by
  have v := h.below (-1) ⟨0,h.zero,by simp [cov]⟩
  rw [map_neg] at v
  linarith

lemma Separator.weak (h : Separator G r f) (a : Cheap G r u) (b : ∀ v, x v ≤ cov u v) :
    f x ≤ f 1 := by
  by_contra! k
  let t := (f x-f 1)/f 1
  have q := h.positive
  have l : 0 < t := div_pos (sub_pos.mpr k) q
  have v : x - t • (1 : V → ℝ) ∈ region G r := by
    refine ⟨u,a,fun i => ?_⟩
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,mul_one]
    linarith [b i]
  have w := h.below _ v
  rw [map_sub,map_smul,smul_eq_mul,show t*f 1 = f x-f 1 from div_mul_cancel₀ _ q.ne'] at w
  linarith

lemma Separator.mono (h : Separator G r f) (b : ∀ v, 0 ≤ x v) : 0 ≤ f x := by
  by_contra! k
  let t := (f 1+1)/(-f x)
  have q := h.positive
  have l : 0 < t := div_pos (by linarith) (by linarith)
  have v : ∀ i, (-(t • x)) i ≤ cov 0 i := by
    intro i
    simp [cov,mul_nonneg l.le (b i)]
  have e := h.weak h.zero v
  rw [map_neg,map_smul,smul_eq_mul,← mul_neg,
    show t*(-f x) = f 1+1 from div_mul_cancel₀ _ (by linarith)] at e
  linarith

end FracDenom.ProductDual
