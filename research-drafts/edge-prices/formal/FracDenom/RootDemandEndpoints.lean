/-
The alternating increments and the old and new price sequences.
-/
import FracDenom.RootDemandNamed

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}



open Neighborhood.Node

noncomputable def cost (F : SimpleGraph (V ⊕ W)) (s d : ℕ) :=
  s+(d+1)/2+price F s (d/2)

lemma odd (F : SimpleGraph (V ⊕ W)) (s m : ℕ) :
    cost F s (2*m+1) = cost F s (2*m) + 1 := by
  unfold cost
  rw [show (2*m+1)/2 = 2*m/2 by omega]
  omega

lemma even (F : SimpleGraph (V ⊕ W)) (s m : ℕ) :
    cost F s (2*m+2) + price F s m = cost F s (2*m+1) + price F s (m+1) := by
  unfold cost
  rw [show (2*m+1)/2 = m by omega,show (2*m+2)/2 = m+1 by omega]
  omega

variable [Fintype V] [Fintype W]

theorem base (F : SimpleGraph (V ⊕ W)) (s : ℕ) :
    foldPrice (doubled F) s = s + foldPrice F s := by
  apply le_antisymm
  · have h : pairCount (doubled F) a b s (s+foldPrice F s) (s-0) :=
      (test (Nat.zero_le _)).mpr (by simp [flat])
    obtain ⟨Ω,i,j,f,p,_⟩ := h
    exact HasFold.bound ⟨Ω,i,p,⟨f⟩⟩
  obtain ⟨Ω,i,e,⟨f⟩⟩ := foldPrice.has (doubled F) s
  have h := lower f rfl
  have l := limit (increase (has F s (#(f.colors a \ f.colors b)/2)) 0)
  rw [flat] at l
  omega

theorem closed (F : SimpleGraph (V ⊕ W)) (s : ℕ) :
    foldPrice (doubled F ⊔ SimpleGraph.edge a b) s = cost F s s := by
  have h (n) : HasFold (doubled F ⊔ SimpleGraph.edge a b) s n ↔ cost F s s ≤ n := by
    rw [← pairCount.join_iff (by simp)]
    simpa [cost] using test (F := F) (n := n) (le_refl s)
  exact le_antisymm ((h _).mpr le_rfl).bound ((h _).mp (foldPrice.has _ _))

end FracDenom.RootDemand
