/-
The exact contribution of all premises strictly above an integer line at one spare name.
-/
import FracDenom.IntegerLineSample

open Finset SimpleGraph
namespace FracDenom.IntegerLine

open Rings Palettes Pentagon
variable {c n s t u : ℕ} {H J : Finset (ℕ × ℕ)} {V : Type} {G : SimpleGraph V}

theorem peel (h : Bounds c H) (ht : 0 < t) {x : ℕ × ℕ} (hx : x ∈ H) (hl : c*x.1 < x.2)
    (he : Entails H t (c*t+1)) :
    Entails (H.erase x) t (c*t+1) ∨
      x.1 ≤ t ∧ x.2 = c*x.1+1 ∧ t-x.1 ∈ sums c (H.erase x) := by
  have hs := h.pos x hx
  obtain ⟨V,i,G,hg,hf,ho,hy,hm,-⟩ := sample (h.restrict (erase_subset x H)) ht
  have hn : HasFold (Splice.tensor G (Farey.kg x.2 x.1 hs)) t (c*t+1) := by
    apply he _ inferInstance
    intro y hy
    by_cases e : y = x
    · subst y
      exact Splice.snd _ (Median.kg_names _ hs)
    exact Splice.fst _ (ho _ (mem_erase.mpr ⟨e,hy⟩))
  rcases (Median.factor hf hg h.high hl hs).mp hn with hk|⟨hts,hh,hu⟩
  · exact Or.inl (hy hk)
  exact Or.inr ⟨hts,hh,hm _ hu⟩

theorem eliminate (h : Bounds c H) (ht : 0 < t) :
    Entails H t (c*t+1) ↔ Entails (tight c H) t (c*t+1) ∨
      ∃ s ≤ t, (s,c*s+1) ∈ H ∧ t-s ∈ sums c H := by
  refine ⟨?_,?_⟩
  · intro he
    induction H using Finset.strongInductionOn with
    | _ H ih =>
      by_cases e : ∀ x ∈ H, x.2 = c*x.1
      · rw [tight,filter_true_of_mem e]
        exact Or.inl he
      push Not at e
      obtain ⟨x,hx,hl⟩ := e
      have hs := erase_subset x H
      rcases peel h ht hx (lt_of_le_of_ne (h.floor _ hx) (Ne.symm hl)) he with
        hp|⟨hts,hh,hu⟩
      · rcases ih _ (erase_ssubset hx) (h.restrict hs) hp with hk|⟨s,hts,hh,hu⟩
        · exact Or.inl fun V j G wh =>
            hk V j G fun y hy => wh y (filter_subset_filter _ hs hy)
        exact Or.inr ⟨s,hts,hs hh,sums_mono hs hu⟩
      exact Or.inr ⟨x.1,hts,by rw [← hh]; exact hx,sums_mono hs hu⟩
  rintro (he|⟨s,hs,hh,hu⟩)
  · exact fun V j G wh => he V j G fun x hx => wh x (mem_filter.mp hx).1
  exact append hs hh hu

end FracDenom.IntegerLine
