/-
A coordinate star meets every frame, and reading one
coordinate supplies an actual coloring.
-/
import FracDenom.PentagonProjection

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {I : Type} {D : I → ℕ} {k l : I} {i j : Site}
variable {R S : Series D} {A : Tuples D → Prop} {x : I → ℕ}

variable [Nonempty I]

def readout (D : I → ℕ) (k : I) : Fold (graph D) (Name (D k)) (fold (D k)) :=
  ⟨fun X => (X k).val,fun X => (X k).property,fun _ _ h => h k⟩

theorem transversal_iff [Fintype I] :
    Transversal A ↔ ∃ k, ∃ x : Name (D k), ∀ X, A X ↔ x ∈ (X k).val := by
  classical
  refine ⟨Transversal.star,?_⟩
  rintro ⟨k,x,h⟩
  rw [show A = fun X => x ∈ (X k).val from funext fun X => propext (h X)]
  exact meeting (readout D k) (ZMod.card _) x

theorem palette_iff [Fintype I] (D : I → ℕ) (b : ℕ) :
    HasFold (graph D) (fold b) (size b) ↔ ∃ k, D k = b := by
  classical
  constructor
  · rintro ⟨Ω,i,he,⟨F⟩⟩
    obtain ⟨k,hk,_⟩ := projection F he
    exact ⟨k,hk⟩
  rintro ⟨k,rfl⟩
  exact ⟨Name (D k),inferInstance,ZMod.card _,⟨readout D k⟩⟩

end FracDenom.Pentagon
