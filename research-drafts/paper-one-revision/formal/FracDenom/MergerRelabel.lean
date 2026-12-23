/-
Row relabeling on marked positions preserves loss. A variable rule needs at least two positions.
-/
import FracDenom.MergerProfile

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]
variable {M N : Marks X I}


theorem Profile.relabel (p : Profile F x M) (σ : Equiv.Perm I)
    (h : ∀ y ∈ M.src, place M g y = σ (place M f y))
    (a : Loss F x f) : Loss F x g := by
  rcases p with ⟨_,p⟩|⟨_,p|p⟩
  · exact (not_loss.mpr (p f) a).elim
  · obtain ⟨i,hi⟩ := (p f).mp a
    exact (p g).mpr ⟨σ i,fun y hy => (h y hy).trans (congrArg σ (hi y hy))⟩
  apply (p.2 g).mpr
  intro i
  have he : occurrences M g i = occurrences M f (σ.symm i) := by
    unfold occurrences
    congr 1
    apply filter_congr
    intro y hy
    rw [h y hy,Equiv.eq_symm_apply]
  rw [he]
  exact (p.2 f).mp a _

theorem Profile.same (p : Profile F x M) (h : ∀ y ∈ M.src, place M g y = place M f y) :
    Loss F x f ↔ Loss F x g :=
  ⟨p.relabel (Equiv.refl I) h,p.relabel (Equiv.refl I) fun y hy => (h y hy).symm⟩

theorem Profile.two (p : Profile F x M) (a : Loss F x f) : 2 ≤ M.src.card := by
  obtain ⟨g,hg⟩ := reaches F x
  by_contra! e
  apply not_loss.mpr hg
  by_cases h : M.src.Nonempty
  · obtain ⟨z,hz⟩ := h
    refine p.relabel (Equiv.swap (place M f z) (place M g z)) ?_ a
    intro y hy
    rw [card_le_one_iff.mp (show M.src.card ≤ 1 by omega) hy hz,Equiv.swap_apply_left]
  exact (p.same fun _ hy => (h ⟨_,hy⟩).elim).mp a

theorem Profile.cases (p : Profile F x M) :
    (M.src = ∅ ∧ Fixed F x) ∨
    (2 ≤ M.src.card ∧ (∃ f, Loss F x f) ∧ (Group F x M ∨ ModTwo F x M)) := by
  rcases p with h|h
  · exact .inl h
  exact .inr ⟨Profile.two (.inr h) h.1.choose_spec,h⟩

end FracDenom.Merger
