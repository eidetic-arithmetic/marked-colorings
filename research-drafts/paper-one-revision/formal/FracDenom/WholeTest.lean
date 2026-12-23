/-
Extract a representation from an actual fold of the simultaneous disjointness graph.
-/
import FracDenom.WholeExclusion

open Finset SimpleGraph
namespace FracDenom.Whole


open scoped Classical
open Blocks
variable {U I E K Ω : Type} [Fintype U] [Fintype I] [Fintype E] [Fintype K] [Fintype Ω]
variable {g : U → K} {e : E → K} {s d : K → ℕ} {c t : ℕ}

variable [Nonempty U]

def baseMap (E : Type) (u : U) (i : I) : Names U I E := .inl (u,i)

omit [Fintype E] [Fintype K] [Fintype I] [Nonempty U] in
theorem packing (g : U → K) (e : E → K) :
    Packing (owner g e) (Blocks.count g) g (baseMap (I:=I) E) := by
  refine ⟨?_,fun _ _ => rfl,fun _ => rfl⟩
  intro x y i j h
  simpa [baseMap] using h

omit [Fintype E] [Fintype K] [Fintype I] [Fintype U] [Nonempty U] in
theorem extras (g : U → K) (e : E → K) :
    Extras (owner g e) (baseMap (I:=I) E) e Sum.inr :=
  ⟨Sum.inr_injective,fun _ _ _ => by simp [baseMap],fun _ => rfl⟩

omit [Fintype E] [Fintype K] in
theorem read_fold (hc : 3 ≤ Fintype.card I)
    (h : Fintype.card Ω+2 = Fintype.card I*t+Fintype.card I)
    (p : Fold (test I g e) Ω t) :
    ∃ L : Finset (Names U I E) → Finset Ω,
      Panels.Color I t (owner g e) (Blocks.count g) L := by
  let L (A : Finset (Names U I E)) :=
    if u : Blocks.Panel I g e A then p.colors ⟨A,u⟩ else ∅
  refine ⟨L,hc,h,?_,?_⟩
  · intro S k
    change Blocks.Panel I g e S at k
    simp [L,k,p.size]
  intro S T a b n
  change Blocks.Panel I g e S at a
  change Blocks.Panel I g e T at b
  simp [L,a,b]
  exact p.separate n

theorem extract (hg : Function.Surjective g) (hc : 3 ≤ Fintype.card I)
    (w : HasFold (test I g e) t (Fintype.card I*t+(Fintype.card I-2))) :
    Fits (Blocks.count g) (Blocks.count e) t (Fintype.card I-2) ∨
      Fits (Blocks.count g) (Blocks.count e) (t+1) 0 := by
  obtain ⟨Ω,j,ho,⟨p⟩⟩ := w
  obtain ⟨L,k⟩ := read_fold hc (by omega) p
  exact necessary k (packing g e) (extras g e) hg

end FracDenom.Whole
