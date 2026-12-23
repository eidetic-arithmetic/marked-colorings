/-
The whole price sequence survives. The statement with names
allows an arbitrary predicate on the colors of marked fibers.
-/
import FracDenom.SelectLists
import FracDenom.SwingClass

open SimpleGraph Finset
namespace FracDenom.Selection
open Girth
variable {V Ω I : Type} {s n t : ℕ} {R : SimpleGraph V}
    {H : SimpleGraph (Point V n)}

def names (V Ω : Type) : Conflict V Ω 1 where
  ban _ _ c := {c}
  rev := by simp [eq_comm]
  width := by simp

theorem ordinary {f : V → Finset Ω} : Compatible (names V Ω) R f ↔
    ∀ ⦃x y⦄, R.Adj x y → Disjoint (f x) (f y) := by
  constructor
  · exact fun h _ _ he => disjoint_left.mpr fun _ ha hb => h he ha hb (mem_singleton_self _)
  intro h x y e c hc d hd ht
  have eq : d = c := mem_singleton.mp ht
  exact disjoint_left.mp (h e) hc (eq ▸ hd)

namespace Uniform
variable (h : Uniform R 1 H)
include h

theorem folds [Fintype Ω] (f : Fold H Ω s) :
    ∃ F : Fold R Ω s, ∀ v,
      (∀ a, (∀ i, a ∈ f.colors (v,i)) → a ∈ F.colors v) ∧
      (∀ a ∈ F.colors v, ∃ i, a ∈ f.colors (v,i)) := by
  have hu : Upstairs (names V Ω) H f.colors := by
    intro x y e c hc d hd ht
    have eq : d = c := mem_singleton.mp ht
    exact disjoint_left.mp (f.separate e) hc (eq ▸ hd)
  obtain ⟨F,hF,hc⟩ := h.exact_sizes hu (d := fun _ => s) (fun _ _ => f.size _)
  exact ⟨⟨F,fun _ => (hc _).1,ordinary.mp hF⟩,fun _ => (hc _).2⟩

theorem marked [Fintype Ω] (a : I → V) (P : (I → Finset Ω) → Prop) (s : ℕ) :
    (∃ f : Fold H Ω s, ∃ M, P M ∧ ∀ i j, f.colors (a i,j) = M i) ↔
      ∃ F : Fold R Ω s, P (F.colors ∘ a) := by
  constructor
  · rintro ⟨f,M,hM,he⟩
    obtain ⟨F,hF⟩ := h.folds f
    refine ⟨F,?_⟩
    have eq : F.colors ∘ a = M := by
      funext i
      ext c
      change c ∈ F.colors (a i) ↔ _
      constructor
      · intro hc
        obtain ⟨j,hj⟩ := (hF _).2 c hc
        rwa [he] at hj
      exact fun hc => (hF _).1 c (fun j => by rwa [he])
    rwa [eq]
  rintro ⟨F,hF⟩
  exact ⟨F.pull Prod.fst (fun _ _ e => h.edges e),_,hF,fun _ _ => rfl⟩

theorem has : HasFold H s t ↔ HasFold R s t := by
  constructor
  · rintro ⟨Ω,i,he,⟨f⟩⟩
    exact ⟨Ω,i,he,⟨(h.folds f).choose⟩⟩
  rintro ⟨Ω,i,he,⟨F⟩⟩
  exact ⟨Ω,i,he,⟨F.pull Prod.fst (fun _ _ e => h.edges e)⟩⟩

variable [Fintype V]

theorem prices (s : ℕ) : foldPrice H s = foldPrice R s := by
  apply eq_of_forall_ge_iff
  intro t
  rw [foldPrice.le,foldPrice.le,h.has]

variable [DecidableEq V]

theorem fraction : fracChromaticNumber H = fracChromaticNumber R := by
  obtain ⟨q,hq,ht,hu⟩ := Swing.common H R
  apply mul_right_cancel₀ (show (q:ℝ) ≠ 0 by positivity)
  rw [← foldPrice.tight_iff.mp ht,← foldPrice.tight_iff.mp hu,h.prices]

theorem tight (s : ℕ) : TightFold H s ↔ TightFold R s := by
  rw [foldPrice.tight_iff,foldPrice.tight_iff,h.prices,h.fraction]

end Uniform
end FracDenom.Selection
