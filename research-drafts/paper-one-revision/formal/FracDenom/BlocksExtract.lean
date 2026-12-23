/-
Extract a tuple of multiplicities from a coloring of the disjointness graph.
-/
import FracDenom.BlocksPanels

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {U E K : Type} [Fintype U] [DecidableEq U] [DecidableEq E]
    {g : U → K} {e : E → K}
variable [DecidableEq K] [Fintype K] [Fintype E]

variable [Nonempty U]

omit [Fintype K] [Fintype E] [DecidableEq Ω] in
theorem of_fold (w : Room I Ω t d) (f : Fold (test I g e) Ω t) :
    ∃ L, Law t d g e (L : Finset (Names U I E) → Finset Ω) := by
  classical
  let L (A : Finset (Names U I E)) :=
    if h : Panel I g e A then f.colors ⟨A,h⟩ else ∅
  refine ⟨L,w,?_,?_⟩
  · intro v hv
    simp [L,hv.panel,f.size]
  intro v z hv hz he
  simp [L,hv.panel,hz.panel]
  apply f.separate
  show Disjoint (univ.image v) (univ.image z)
  apply Finset.disjoint_left.mpr
  intro x h1 h2
  obtain ⟨u,_,rfl⟩ := mem_image.mp h1
  obtain ⟨b,_,hb⟩ := mem_image.mp h2
  exact he u b hb.symm

theorem extract (hg : Function.Surjective g)
    (h2 : d+2 < Fintype.card I)
    (h : HasFold (test I g e) t (Fintype.card I*t+d)) :
    ∃ v : K → ℕ, (∑ k, count g k * v k) = t ∧ ∑ k, count e k * v k ≤ d := by
  classical
  obtain ⟨Ω,i,ho,⟨f⟩⟩ := h
  obtain ⟨L,hl⟩ := of_fold ⟨h2,ho⟩ f
  exact hl.cost hg

end FracDenom.Blocks
