/-
Reading the entire distribution on binary membership patterns. Real
observables include every indicator and all higher joint moments.
-/
import FracDenom.Guarded

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom
variable {V U I Ω : Type} [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
    [Fintype Ω] {G : SimpleGraph V} {H : SimpleGraph U}

/-- Aggregate an arbitrary finite family of weighted independent sets. -/
theorem frac_of_family (J : Ω → Finset V) (p : Ω → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hi : ∀ i, p i ≠ 0 → G.IsIndepSet (J i : Set V))
    (hc : ∀ v, 1 ≤ ∑ i ∈ univ.filter (fun i => v ∈ J i), p i) :
    ∃ f : FracColoring G, f.weight = ∑ i, p i ∧
      ∀ t : Finset V → ℝ, ∑ A, f.w A * t A = ∑ i, p i * t (J i) := by
  let w (A) := ∑ i ∈ univ.filter (fun i => J i = A), p i
  have he (t : Finset V → ℝ) : ∑ A, w A * t A = ∑ i, p i * t (J i) := by
    unfold w
    rw [← sum_fiberwise univ J (fun i => p i * t (J i))]
    refine sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  refine ⟨⟨w,fun A => sum_nonneg fun _ _ => hn _,fun A ha => ?_,fun v => ?_⟩,?_,he⟩
  · refine sum_eq_zero fun i h => ?_
    by_contra hp
    exact ha ((mem_filter.mp h).2 ▸ hi i hp)
  · have ht := he (fun A => if v ∈ A then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero,← Finset.sum_filter] at ht
    exact (hc v).trans_eq ht.symm
  · simpa [FracColoring.weight] using he (fun _ => 1)

/-- The membership vector read on one color class. -/
def bits (b : I → V) (A : Finset V) (i : I) := decide (b i ∈ A)

noncomputable def observe (a : V) (b : I → V) (k : (I → Bool) → ℝ) (A : Finset V) : ℝ :=
  if a ∈ A then k (bits b A) else 0

noncomputable def law (p : Ω → ℝ) (σ : Ω → I → Bool) (k : (I → Bool) → ℝ) :=
  ∑ i, p i * k (σ i)

noncomputable def anchorLaw (f : FracColoring G) (a : V) (b : I → V) (k : (I → Bool) → ℝ) :=
  ∑ A, f.w A * observe a b k A

lemma observe_transport {a : V} {b : I → V} {x : U} {y : I → U}
    {A : Finset V} {B : Finset U} (ha : a ∈ A ↔ x ∈ B) (hb : ∀ i, b i ∈ A ↔ y i ∈ B)
    (k : (I → Bool) → ℝ) : observe a b k A = observe x y k B := by
  have he : bits b A = bits y B := funext fun i => by simp [bits,hb]
  unfold observe; simp only [ha,he]

lemma law_push (f : FracColoring G) (g : FracColoring H) (F : Finset V → Finset U)
    {a : V} {b : I → V} {x : U} {y : I → U} (hw : g.w = pushW F f.w)
    (ha : ∀ A, a ∈ A ↔ x ∈ F A) (hb : ∀ A i, b i ∈ A ↔ y i ∈ F A) :
    anchorLaw g x y = anchorLaw f a b := by
  funext k
  unfold anchorLaw
  rw [hw,sum_pushW]
  exact sum_congr rfl fun A _ => by rw [observe_transport (ha A) (hb A) k]

lemma law_restrict {J : Type} (f : FracColoring G) (a : V) (b : I → V) (v : J → I)
    (k : (J → Bool) → ℝ) :
    anchorLaw f a (b ∘ v) k = anchorLaw f a b (fun z => k (z ∘ v)) := rfl

lemma law_indicator (p : Ω → ℝ) (σ : Ω → I → Bool) (i : I) :
    law p σ (fun v => if v i then 1 else 0) = Direct.mass p σ i := by
  simp [law,Direct.mass,sum_filter]

lemma anchor_indicator (f : FracColoring G) (a : V) (b : I → V) (i : I) :
    anchorLaw f a b (fun v => if v i then 1 else 0) = eventMass f.w {a} {b i} := by
  simp only [anchorLaw,eventMass,Finset.sum_filter]
  refine sum_congr rfl fun A _ => ?_
  by_cases h : a ∈ A <;> by_cases hi : b i ∈ A <;>
    simp [observe,bits,MeetsBoth,Finset.Nonempty,h,hi]

lemma anchor_total (f : FracColoring G) (a : V) (b : I → V) :
    anchorLaw f a b (fun _ => 1) = ∑ A ∈ univ.filter (fun A => a ∈ A), f.w A := by
  simp [anchorLaw,observe,sum_filter]


lemma Sectors.Sys.Meets.sameLaw {C E Ω' : Type} [Fintype Ω'] {Y : Sectors.Sys I C E}
    {p : Ω → ℝ} {q : Ω' → ℝ} {σ : Ω → I → Bool} {τ : Ω' → I → Bool}
    (h : Y.Meets p σ) (hn : ∀ j, 0 ≤ q j) (he : law p σ = law q τ) : Y.Meets q τ := by
  classical
  refine ⟨hn,?_,?_,fun e => ?_⟩
  · have ht := congrFun he (fun _ => 1)
    simpa [law,h.total] using ht.symm
  · let k : (I → Bool) → ℝ := fun z => if Y.Ok z then 0 else 1
    have hk : law q τ k = 0 := by
      rw [← he]
      refine sum_eq_zero fun i _ => ?_
      by_cases hi : p i = 0
      · rw [hi,zero_mul]
      · simp [k,h.ok i hi]
    intro j hj
    have hp (i) (_ : i ∈ (univ : Finset Ω')) : 0 ≤ q i * k (τ i) := by
      apply mul_nonneg (hn i)
      unfold k; split <;> norm_num
    have hz := (Finset.sum_eq_zero_iff_of_nonneg hp).mp hk j (mem_univ _)
    by_contra he'
    exact hj (by simpa [k,he'] using hz)
  · change Direct.mass q τ _ = Direct.mass q τ _
    rw [← law_indicator,← law_indicator,← he,law_indicator,law_indicator]
    exact h.count e

end FracDenom
