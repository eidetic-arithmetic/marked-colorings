/-
A single occurring color class can always be protected under trimming.
Consequently the finite tests on a weight slice or on the optimum may
use literal folds to check containment in any prescribed set of classes.
-/
import FracDenom.Cleared
import FracDenom.FixedFace

open Finset SimpleGraph
namespace FracDenom
open LPBasis

variable {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
    {s n p k : ℕ} {I : Finset V}

omit [Fintype V] [DecidableEq V] in
private lemma zero_mix (I : Finset V) : Mixtures (fun w => w I = 0) := by
  intro x y hx hy u v _ _ _
  simp [hx,hy]

/-- Trimming retains a specified class, even on a slice with excess coverage. -/
theorem cleared_class (f : FracColoring G) (hs : 0 < s) (hc : Clears s f.w)
    (hn : (s:ℝ)*f.weight = n) (hi : f.w I ≠ 0) :
    ∃ g : Fold G (Fin n) s, ∃ i, g.cls i = I := by
  obtain ⟨J,C,hJ,hc',hd,-,he⟩ := cleared_list hc hn
  have hz : hist J univ I ≠ 0 := by
    intro hz
    have h := hJ I
    rw [hz,Nat.cast_zero] at h
    exact (mul_ne_zero (by positivity) hi) h.symm
  obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero hz)
  obtain ⟨g,hg⟩ := Fold.trim_keep C hc' hd {i} (by simpa)
  refine ⟨g,i,?_⟩
  ext x
  rw [Fold.mem_cls,hg i (mem_singleton_self _) x,he,(mem_filter.mp hi).2]

theorem Fold.class_pos {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (g : Fold G Ω s) (hs : 0 < s) (i : Ω) :
    0 < (g.fractional hs).w (g.cls i) := by
  have hc : 0 < g.mult (g.cls i) := card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  exact div_pos (by exact_mod_cast hc) (by positivity)

theorem rational_class_test (G : SimpleGraph V) (I : Finset V) (p : ℕ) (hk : 0 < k) :
    (∃ f : FracColoring G, f.weight = (p:ℝ)/k ∧ 0 < f.w I) ↔
      ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card V + 1) ∧
        ∃ g : Fold G (Fin (p*q)) (k*q), ∃ i, g.cls i = I := by
  constructor
  · rintro ⟨f,hf,hi⟩
    by_contra hn
    apply hi.ne'
    apply f.induction_at_weight hk hf (zero_mix I)
    intro g e _ q hq hb hc
    by_contra hj
    refine hn ⟨q,hq,hb,cleared_class g (Nat.mul_pos hk hq) hc ?_ hj⟩
    rw [e.same,hf]
    push_cast
    field_simp
  · rintro ⟨q,hq,_,g,i,rfl⟩
    refine ⟨g.fractional (Nat.mul_pos hk hq),?_,g.class_pos _ i⟩
    rw [Fold.fractional_weight,Fintype.card_fin]
    push_cast
    field_simp

theorem optimal_class_test (hv : Nonempty V) (G : SimpleGraph V) (I : Finset V) :
    (∃ f : FracColoring G, f.weight = fracChromaticNumber G ∧ 0 < f.w I) ↔
      ∃ s, 0 < s ∧ s ≤ rayBound (Fintype.card V) ∧
        ∃ n : ℕ, (s:ℝ)*fracChromaticNumber G = n ∧
          ∃ g : Fold G (Fin n) s, ∃ i, g.cls i = I := by
  constructor
  · rintro ⟨f,hf,hi⟩
    by_contra hn
    apply hi.ne'
    apply f.induction_at_optimum hv hf (zero_mix I)
    intro g e _ s hs hb hc
    by_contra hj
    choose w hw using (show Clears s g.w from hc)
    have h : (s:ℝ) * g.weight = ∑ J, w J := by
      simp only [FracColoring.weight,Finset.mul_sum,hw,Nat.cast_sum]
    refine hn ⟨s,hs,hb,∑ J, w J,?_,cleared_class g hs hc ?_ hj⟩
    · rw [← hf,← e.same,h]
    · exact h
  · rintro ⟨s,hs,_,n,hn,g,i,rfl⟩
    refine ⟨g.fractional hs,?_,g.class_pos hs i⟩
    rw [Fold.fractional_weight,Fintype.card_fin,← hn,mul_div_cancel_left₀ _ (by positivity)]

/-- The criterion works on the fixed vertex set, without relabeling any classes. -/
theorem preserves_slice_iff (G H : SimpleGraph V) (c : ℝ) :
    (∀ f : FracColoring G, f.weight = c → ∃ g : FracColoring H, g.w = f.w) ↔
    (∀ I, (∃ f : FracColoring G, f.weight = c ∧ 0 < f.w I) →
      H.IsIndepSet (I : Set V)) := by
  constructor
  · rintro h I ⟨f,hf,hi⟩
    obtain ⟨g,hg⟩ := h f hf
    by_contra he
    exact hi.ne' (hg ▸ g.indep I he)
  · intro h f hf
    refine ⟨⟨f.w,f.nonneg,?_,f.cover⟩,rfl⟩
    intro I hi
    by_contra he
    exact hi (h I ⟨f,hf,lt_of_le_of_ne (f.nonneg I) (Ne.symm he)⟩)

theorem preserves_sets_iff (G H : SimpleGraph V) (n s : ℕ) :
    PreservesSets G H (Fin n) s ↔
      ∀ (f : Fold G (Fin n) s) i, H.IsIndepSet (f.cls i : Set V) := by
  constructor
  · intro h f i x hx y hy _ e
    exact disjoint_left.mp (h f e) ((f.mem_cls _ _).mp hx) ((f.mem_cls _ _).mp hy)
  · intro h f x y e
    exact disjoint_left.mpr fun {i} hx hy =>
      h f i ((f.mem_cls _ _).mpr hx) ((f.mem_cls _ _).mpr hy) e.ne e

theorem rational_face_iff (G H : SimpleGraph V) (p : ℕ) (hk : 0 < k) :
    (∀ f : FracColoring G, f.weight = (p:ℝ)/k → ∃ g : FracColoring H, g.w = f.w) ↔
      ∀ q, 0 < q → q ≤ rayBound (Fintype.card V + 1) →
        PreservesSets G H (Fin (p*q)) (k*q) := by
  simp only [preserves_slice_iff,rational_class_test G _ p hk,preserves_sets_iff]
  constructor
  · exact fun h q hq hb g i => h _ ⟨q,hq,hb,g,i,rfl⟩
  · rintro h _ ⟨q,hq,hb,g,i,rfl⟩
    exact h q hq hb g i

theorem optimal_face_iff (hv : Nonempty V) (G H : SimpleGraph V) :
    (∀ f : FracColoring G, f.weight = fracChromaticNumber G → ∃ g : FracColoring H, g.w = f.w) ↔
      ∀ s, 0 < s → s ≤ rayBound (Fintype.card V) →
        ∀ n : ℕ, (s:ℝ)*fracChromaticNumber G = n → PreservesSets G H (Fin n) s := by
  simp only [preserves_slice_iff,optimal_class_test hv,preserves_sets_iff]
  constructor
  · exact fun h s hs hb n hn g i => h _ ⟨s,hs,hb,n,hn,g,i,rfl⟩
  · rintro h _ ⟨s,hs,hb,n,hn,g,i,rfl⟩
    exact h s hs hb n hn g i

end FracDenom
