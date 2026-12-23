/-
The uncentered matrix measure. The mass for the zero matrix includes
the p-3 exterior bins, whatever happens on the input graph.
-/
import FracDenom.CircleLaw

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V W : Type} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {p k : ℕ} [NeZero p]

noncomputable def measure (f : FracColoring H) (a b : V → W) (φ : Pattern V → ℝ) :=
  ∑ J, f.w J * φ (pattern a b J)

lemma center (f : FracColoring H) (a b : V → W) (r : ℕ) (φ : Pattern V → ℝ) :
    readout (test a b r) f.w φ =
      r * (measure f a b φ - f.weight * φ (fun _ => false)) := by
  simp only [readout,test,mul_left_comm _ (r:ℝ),← Finset.mul_sum,mul_sub,sum_sub_distrib,
    measure,FracColoring.weight,Finset.sum_mul]

variable [Fintype V] [DecidableEq V] {F : SimpleGraph V} (h : Ratio p k)

include h

theorem matrix_iff (hc : F.Connected) (μ : (Pattern V → ℝ) → ℝ) :
    (∃ g : FracColoring (graph p k F), g.weight = (p:ℝ)/k ∧
      ∀ φ, (k:ℝ) * measure g (X p k) (Y p) φ = μ φ) ↔
    ∃ f : FracColoring F, f.weight = 3 ∧ (∀ x, f.TightAt x) ∧
      ∀ φ, measure f id id φ + ((p:ℝ)-3)*φ (fun _ => false) = μ φ := by
  have hk : (k:ℝ) ≠ 0 := by exact_mod_cast h.den.ne'
  have e (f : FracColoring F) (g : FracColoring (graph p k F)) (hf : f.weight = 3)
      (hg : g.weight = (p:ℝ)/k)
      (he : readout (test id id 1) f.w = readout (test (X p k) (Y p) k) g.w) (φ) :
      measure f id id φ + ((p:ℝ)-3)*φ (fun _ => false) = (k:ℝ) * measure g (X p k) (Y p) φ := by
    have hx := congrFun he φ
    rw [center,center,hf,hg,Nat.cast_one,one_mul,mul_sub,← mul_assoc,mul_div_cancel₀ _ hk] at hx
    linarith
  constructor
  · rintro ⟨g,hg,hm⟩
    obtain ⟨f,hf,ht,he⟩ := real_restrict h hc g hg
    exact ⟨f,hf,ht,fun φ => (e f g hf hg he.symm φ).trans (hm φ)⟩
  · rintro ⟨f,hf,ht,hm⟩
    obtain ⟨g,hg,-,he⟩ := real_lift h f hf ht
    exact ⟨g,hg,fun φ => (e f g hf hg he φ).symm.trans (hm φ)⟩

end FracDenom.Rings
