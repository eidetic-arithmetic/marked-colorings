/-
A finite test for inclusion of linear images. Source and target may
have different graphs, weights, and coefficient tables.
-/
import FracDenom.ColorInduction

open Finset

namespace FracDenom
variable {V W I : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} {b : ℕ} {c : ℝ}

noncomputable def readout (u : I → Finset V → ℝ) (x : Finset V → ℝ) (i : I) : ℝ :=
  ∑ A, x A * u i A

omit [DecidableEq V] in
lemma readout_add (u : I → Finset V → ℝ) (x y : Finset V → ℝ) (a : ℝ) (i : I) :
    readout u (fun A => x A + a*y A) i = readout u x i + a * readout u y i := by
  simp only [readout,add_mul,mul_assoc,sum_add_distrib,Finset.mul_sum]

lemma readout_int (u : I → Finset V → ℝ) {s : ℕ} (l : IntColoring G b s) (h : 0 < s) (i : I) :
    readout u (fun A => (l.w A : ℝ)) i = s * readout u (l.toFrac h).w i := by
  have hp : (s : ℝ) ≠ 0 := by positivity
  rw [readout,readout,Finset.mul_sum]
  exact sum_congr rfl fun A _ => by
    simp only [IntColoring.toFrac,← mul_assoc,mul_div_cancel₀ _ hp]

/-- The target can match all the observations simultaneously. -/
def Answer (H : SimpleGraph W) (c : ℝ) (u : I → Finset V → ℝ)
    (v : I → Finset W → ℝ) (x : Finset V → ℝ) : Prop :=
  ∃ g : FracColoring H, g.weight = c ∧ readout u x = readout v g.w

theorem answer_of_integral (f : FracColoring G) (hf : f.weight = (b+1:ℕ))
    (u : I → Finset V → ℝ) (v : I → Finset W → ℝ)
    (h : ∀ s, ∀ hs : 0 < s, s ≤ testBound (Fintype.card V) (b+1) →
      ∀ l : IntColoring G (b+1) s, (∀ A, f.w A = 0 → l.w A = 0) →
      (∀ x, f.TightAt x → l.TightAt x) → Answer H c u v (l.toFrac hs).w) :
    Answer H c u v f.w := by
  let P (x : Finset V → ℝ) (a : ℝ) :=
    ∃ y : Finset W → ℝ, (∀ A, 0 ≤ y A) ∧ (∀ A : Finset W, ¬ H.IsIndepSet (A : Set W) → y A = 0) ∧
      (∀ w, a ≤ ∑ A ∈ univ.filter (fun A : Finset W => w ∈ A), y A) ∧
      (∑ A, y A) = a*c ∧ readout u x = readout v y
  suffices P f.w 1 by
    obtain ⟨y,hn,hi,hc,hw,he⟩ := this
    exact ⟨⟨y,hn,hi,hc⟩, hw.trans (one_mul _), he⟩
  apply f.induction_on_scale hf
  · exact ⟨fun _ => 0,by simp,by simp,by simp,by simp,funext fun i => by simp [readout]⟩
  · rintro s hs hb l hl ht x a ⟨y,hn,hi,hc,hw,he⟩ t hp
    obtain ⟨g,hg,hm⟩ := h s hs hb l hl ht
    have ht' : 0 ≤ t*s := by positivity
    refine ⟨fun A => y A + (t*s)*g.w A,fun A => add_nonneg (hn A) (mul_nonneg ht' (g.nonneg A)),
      fun A ha => by simp [hi _ ha,g.indep _ ha],fun w => ?_,?_,?_⟩
    · rw [sum_add_distrib,← Finset.mul_sum]
      exact add_le_add (hc w) ((mul_one _).symm.le.trans (mul_le_mul_of_nonneg_left (g.cover w) ht'))
    · change (∑ A, g.w A) = c at hg
      rw [sum_add_distrib,← Finset.mul_sum,hw,hg,add_mul]
    · funext i
      rw [readout_add,readout_add,he,readout_int u l hs,hm,mul_assoc]

/-- Only the order and total weight of the source enter the test cutoff.
The target weight need not be integral. -/
theorem image_test (G : SimpleGraph V) (H : SimpleGraph W) (b : ℕ) (c : ℝ)
    (u : I → Finset V → ℝ) (v : I → Finset W → ℝ) :
    (∀ f : FracColoring G, f.weight = (b+1:ℕ) → Answer H c u v f.w) ↔
    ∀ s, ∀ hs : 0 < s, s ≤ testBound (Fintype.card V) (b+1) →
      ∀ l : IntColoring G (b+1) s, Answer H c u v (l.toFrac hs).w := by
  constructor
  · intro h s hs _ l
    exact h _ (l.toFrac_weight hs)
  · intro h f hf
    exact answer_of_integral f hf u v fun s hs hb l _ _ => h s hs hb l

end FracDenom
