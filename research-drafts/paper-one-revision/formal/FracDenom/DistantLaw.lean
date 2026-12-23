/-
The full joint law at a rational threshold. Passing from palette lifts
to real lifts only uses the finite support bound of the source.
-/
import FracDenom.DistantPalette
import FracDenom.ExactAnswer

open SimpleGraph Finset
namespace FracDenom
variable {V U I W : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W] {p k g : ℕ}

theorem LiftAt.exact {F : SimpleGraph V} {H : SimpleGraph W} {a : I → V} {b : I → W}
    (hk : 0 < k) (h : ∀ t, 0 < t → t ≤ LPBasis.rayBound (Fintype.card V + 1) →
      LiftAt F a H b (Fin (p*t)) (k*t))
    (f : FracColoring F) (hf : f.weight = (p:ℝ)/k) (ht : ∀ x, f.TightAt x) :
    ∃ d : FracColoring H, d.weight = (p:ℝ)/k ∧ (∀ x, d.TightAt x) ∧
      fullLaw f a = fullLaw d b := by
  refine exact_answer_at_weight f hk hf ht H _ (symbolTest a) (symbolTest b) ?_
  intro t hs hb u
  have hp : 0 < t := Nat.pos_of_mul_pos_left hs
  obtain ⟨v,he⟩ := h t hp hb u
  refine ⟨v.fractional hs,?_,v.fractional_tight hs,?_⟩
  · rw [Fold.fractional_weight,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,
      mul_div_mul_right _ _ (by positivity)]
  · funext z
    apply mul_left_cancel₀ (show ((k*t:ℕ):ℝ) ≠ 0 by positivity)
    unfold readout
    rw [u.readout hs,v.readout hs]
    refine sum_congr rfl fun o _ => congrArg z (funext fun i => ?_)
    simp only [bits,Fold.mem_cls,he]

namespace Distant.Mount
variable {d : ℕ} (B : Mount V W U p k g d) (F : SimpleGraph V)

omit [Fintype W] [DecidableEq W] in
theorem law (hk : 0 < k) (μ : ((V → Bool) → ℝ) → ℝ) :
    (∃ d : FracColoring (B.net F), d.weight = (p:ℝ)/k ∧ fullLaw d B.tip = μ) ↔
    ∃ f : FracColoring F, f.weight = (p:ℝ)/k ∧ (∀ x, f.TightAt x) ∧ fullLaw f id = μ := by
  constructor
  · rintro ⟨d,hd,rfl⟩
    obtain ⟨f,hf,ht,he⟩ := LiftAt.exact hk (a := B.tip) (b := id)
      (fun _ _ _ => B.back F (Fintype.card_fin _)) d hd (B.tight_net F d hd)
    exact ⟨f,hf,ht,he.symm⟩
  · rintro ⟨f,hf,ht,rfl⟩
    obtain ⟨d,hd,_,he⟩ := LiftAt.exact hk (a := id) (b := B.tip)
      (fun _ _ _ => (B.same F (Fintype.card_fin _)).1) f hf ht
    exact ⟨d,hd,he.symm⟩

end Distant.Mount
end FracDenom
