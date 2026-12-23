/-
The unconstrained sides still connect the corners. The three
private vertices form a path of length four with the two ends.
-/
import FracDenom.BalanceRequest
import FracDenom.DyadCompile

open SimpleGraph
namespace FracDenom.Balance

variable {scl : ℕ}
open Seam Halves Excess Dyad PlanarEmbed

def pathEdges : List (Fin 5 × Fin 5) := [(0,2),(2,3),(3,4),(4,1)]
def path : SimpleGraph (Fin 5) := drawing pathEdges (by decide)
instance : DecidableRel path.Adj := by unfold path; infer_instance

def pathRank : Fin 5 → Fin 5 → ℕ :=
  ![![0,0,3,2,1],![0,0,1,2,3],![0,1,0,3,2],![0,1,1,0,2],![0,1,1,2,0]]

def pathPts : Fin 5 → ℤ × ℤ := ![(0,0),(4,0),(1,1),(2,1),(3,1)]

theorem path_thin : Thin (n := 3) path := by
  have h : ∀ i, checkDegree pathEdges i ≤ 5 := by decide
  exact ⟨by decide,fun i => (Seam.degree _).trans (h i)⟩

theorem path_tile : Tile (n := 3) path := by
  refine ⟨by decide,?_,⟨_,_,checked (p := pathPts) (by decide +kernel),
      spans (w := 4) (by decide) rfl rfl (by decide)⟩,
    [[0,2,3],[0,3,4],[0,4,1]],by decide,?_⟩
  · apply survives_of_rank _ (pivot (n := 3)) pathRank
    simp only [sup_adj,edge_adj]
    decide +kernel
  have h : ∀ i j, i = j ∨ (path ⊔ edge 0 1).Adj i j →
      hits ([[0,2,3],[0,3,4],[0,4,1]]++[[0,1]]) i j := check_edges (by decide) (by decide)
  exact fun i j a => h i j (a.imp_right Or.inl)

theorem path_fill {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m : ℕ}
    (hn : Fintype.card Ω = (8*scl)*m) (hk : k = (3*scl)*m) (X Y : State Ω k) :
    ∃ F : Fin 5 → State Ω k, Valid path apart F ∧ F 0 = X ∧ F 1 = Y := by
  rw [mul_assoc] at hn hk
  obtain ⟨f,h₁,h₂,h⟩ := free (show Fintype.card Ω = 2*k+2*(scl*m) by omega)
    (by omega) X Y (le_refl 4)
  refine ⟨![f 0,f 4,f 1,f 2,f 3],by_edges (fun _ _ t => Disjoint.symm t) ?_,h₁,h₂⟩
  intro e he
  simp only [pathEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  · exact h 0 (by decide)
  · exact h 1 (by decide)
  · exact h 2 (by decide)
  exact h 3 (by decide)

end FracDenom.Balance
