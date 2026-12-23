/-
The remaining three templates, with their available edges and
explicit width certificates. The shift uses three private vertices.
-/
import FracDenom.DyadTurn
import FracDenom.DyadLists

open SimpleGraph
namespace FracDenom.Dyad
open Seam Halves Excess PlanarEmbed

theorem join_thin : Thin (n := 4) opener := by
  have h : ∀ i, checkDegree openerEdges i ≤ 5 := by decide
  exact ⟨by decide,fun i => (Seam.degree _).trans (h i)⟩

theorem join_tile : Tile (n := 4) opener := by
  refine ⟨by decide,survive_mono opener_survives le_sup_left,
    ⟨_,_,checked (p := startPoints) (by decide +kernel),
      spans (w := 12) (by decide) rfl rfl (by decide)⟩,
    openBags,by decide,?_⟩
  have h : ∀ i j, i = j ∨ (opener ⊔ edge 0 1).Adj i j →
      hits (openBags++[[0,1]]) i j := check_edges (by decide) (by decide)
  exact fun i j a => h i j (a.imp_right Or.inl)

def liftEdges : List (Fin 5 × Fin 5) := [(2,0),(2,1),(4,0),(4,1),(4,3)]
def liftGraph : SimpleGraph (Fin 5) := drawing liftEdges (by decide)
instance : DecidableRel liftGraph.Adj := by unfold liftGraph; infer_instance

def liftRank : Fin 5 → Fin 5 → ℕ :=
  ![![0,0,1,2,1],![0,0,1,2,1],![0,2,0,2,1],![0,2,1,0,1],![0,2,1,2,0]]

def liftPts : Fin 5 → ℤ × ℤ := ![(0,0),(12,0),(6,3),(6,6),(6,9)]

theorem lift_thin : Thin (n := 3) liftGraph := by
  have h : ∀ i, checkDegree liftEdges i ≤ 5 := by decide
  exact ⟨by decide,fun i => (Seam.degree _).trans (h i)⟩

theorem lift_tile : Tile (n := 3) (liftGraph ⊔ edge 2 3) := by
  refine ⟨by decide,survive_mono ?_ le_sup_left,
    ⟨_,_,checked_two (p := liftPts) (by decide +kernel),
      spans (w := 12) (by decide) rfl rfl (by decide)⟩,
    ⟨[[2,3,4],[0,1,2,4]],by decide,check_edges (by decide) (by decide)⟩⟩
  apply survives_of_rank _ (pivot (n := 3)) liftRank
  simp only [sup_adj,edge_adj]
  decide +kernel

theorem lift_iff {Ω : Type} [DecidableEq Ω] {k : ℕ} (P Q A B C : State Ω k) :
    Shift A B C P Q ↔
    ∃ F : Fin 5 → State Ω k, Valid liftGraph apart F ∧
      F 0 = P ∧ F 1 = Q ∧ F 2 = A ∧ F 3 = B ∧ F 4 = C := by
  constructor
  · intro h
    refine ⟨![P,Q,A,B,C],by_edges (fun _ _ h => Disjoint.symm h) ?_,rfl,rfl,rfl,rfl,rfl⟩
    intro d hd
    simp only [liftEdges,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl
    · exact h.ac
    · exact h.ad
    · exact h.cc
    · exact h.cd
    · exact h.cb
  · rintro ⟨F,h,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨h (by decide : liftGraph.Adj 2 0),h (by decide : liftGraph.Adj 2 1),
      h (by decide : liftGraph.Adj 4 0),h (by decide : liftGraph.Adj 4 1),
      h (by decide : liftGraph.Adj 4 3)⟩

def trianglePts : Fin 3 → ℤ × ℤ := ![(0,0),(2,0),(1,1)]

theorem complete_three : (⊥ : SimpleGraph (Fin 3)) ⊔ edge 2 1 ⊔ edge 0 2 ⊔ edge 0 1 = ⊤ := by
  ext i j
  simp only [sup_adj,edge_adj,top_adj,bot_adj]
  revert i j
  decide +kernel

theorem three_survives : Theta.Survives (⊤ : SimpleGraph (Fin 3)) := by
  intro z P h x y hx hy
  by_cases e : x = y
  · rw [e]
  exact h x y hx hy e

theorem three_plane : IsStraightLineEmbedding (⊤ : SimpleGraph (Fin 3))
    (fun x => intToReal (trianglePts x)) := by
  apply isStraightLineEmbedding_of_intCheck [(0,1),(1,2),(0,2)] _ _ (by decide +kernel)
  simp only [top_adj]
  decide

theorem series_tile : Tile (n := 1) ((⊥ : SimpleGraph (Fin 3)) ⊔ edge 2 1 ⊔ edge 0 2) := by
  refine ⟨by decide,?_,⟨_,_,?_,spans (p := trianglePts) (w := 2) (by decide) rfl rfl (by decide)⟩,
    [[0,1,2]],by decide,?_⟩
  · rw [complete_three]
    exact three_survives
  · rw [complete_three]
    exact three_plane
  · have h : ∀ i j : Fin 3, hits [[0,1,2],[0,1]] i j := by decide
    exact fun i j _ => h i j

end FracDenom.Dyad
