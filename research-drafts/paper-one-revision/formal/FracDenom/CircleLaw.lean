/-
Every joint law of the rectangular matrix of pairs at weight p/k
comes from a weight-three exact cover and vice versa. The zero symbol
is accounted for by centering the observations.
-/
import FracDenom.MatrixLaw
import FracDenom.CircleAlign
import FracDenom.CircleCoverage
import FracDenom.ExactAnswer

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V Ω : Type} {F : SimpleGraph V} {p k t : ℕ} [NeZero p]
    (h : Ratio p k)
include h

theorem matched_lift [Fintype Ω] [DecidableEq Ω] (f : Fold F Ω t)
    (hn : Fintype.card Ω = 3*t) :
    ∃ (g : Fold (graph p k F) (Fin (p*t)) (k*t)) (e : Ω ↪ Fin (p*t)), Matches f g e :=
  lift h (Mechanical.balance h (a := 0) (r := 0) (h.den.trans h.lt) (by simp) t)
    (Nat.le_mul_of_pos_left _ h.den) f hn

variable [Fintype V] [DecidableEq V]

theorem real_lift (f : FracColoring F) (hf : f.weight = 3) (ht : ∀ x, f.TightAt x) :
    ExactAnswer (graph p k F) ((p:ℝ)/k) (test id id 1) (test (X p k) (Y p) k) f.w := by
  refine exact_answer_at_weight f (p := 3) (k := 1) one_pos (by norm_num [hf]) ht _ _ _ _ ?_
  intro t
  rw [one_mul]
  intro hs _ g
  obtain ⟨b,e,hb⟩ := matched_lift h g (Fintype.card_fin _)
  have ht' := Nat.mul_pos h.den hs
  refine ⟨b.fractional ht',?_,b.fractional_tight ht',hb.law hs ht'⟩
  rw [Fold.fractional_weight,Fintype.card_fin,Nat.cast_mul,Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity)]

theorem real_restrict (hc : F.Connected) (f : FracColoring (graph p k F))
    (hf : f.weight = (p:ℝ)/k) :
    ExactAnswer F 3 (test (X p k) (Y p) k) (test id id 1) f.w := by
  refine exact_answer_at_weight f h.den hf (tight_all h f hf) _ _ _ _ ?_
  intro t hs _ g
  obtain ⟨P,b,hP,hb⟩ := matched_restrict h g (Fintype.card_fin _) hc
  have ht : 0 < t := Nat.pos_of_mul_pos_left hs
  refine ⟨b.fractional ht,?_,b.fractional_tight ht,(hb.law ht hs).symm⟩
  rw [Fold.fractional_weight,Fintype.card_coe,hP,Nat.cast_mul,
    mul_div_cancel_right₀ _ (by positivity)]
  norm_num

theorem law_iff (hc : F.Connected) (μ : (Pattern V → ℝ) → ℝ) :
    (∃ f : FracColoring (graph p k F), f.weight = (p:ℝ)/k ∧
      readout (test (X p k) (Y p) k) f.w = μ) ↔
    ∃ g : FracColoring F, g.weight = 3 ∧ (∀ x, g.TightAt x) ∧
      readout (test id id 1) g.w = μ := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    obtain ⟨g,hg,ht,he⟩ := real_restrict h hc f hf
    exact ⟨g,hg,ht,he.symm⟩
  · rintro ⟨g,hg,ht,rfl⟩
    obtain ⟨f,hf,-,he⟩ := real_lift h g hg ht
    exact ⟨f,hf,he.symm⟩

end FracDenom.Rings
