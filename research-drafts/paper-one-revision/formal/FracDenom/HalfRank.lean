/-
For each deleted vertex, distances in the remaining piece
certify a path to a common root by strict descent.
-/
import FracDenom.HalfCell
import FracDenom.SeamConnect

open SimpleGraph
namespace FracDenom.Halves
open Seam Theta

def pivot {n : ℕ} (x : Fin (n+2)) : Fin (n+2) := if x = 0 then 1 else 0

def openerRank : Fin 6 → Fin 6 → ℕ :=
  ![![0,0,1,1,2,2],
    ![0,0,1,1,2,2],
    ![0,2,0,1,3,2],
    ![0,2,1,0,2,3],
    ![0,2,1,1,0,2],
    ![0,2,1,1,2,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem opener_survives : Survives opener :=
  survives_of_rank opener (pivot (n := 4)) openerRank (by decide +kernel)

def cellRank : Fin 22 → Fin 22 → ℕ :=
  ![![0,0,2,2,2,4,3,3,1,1,1,1,2,2,3,3,4,4,3,3,4,4],
    ![0,0,2,2,3,1,1,1,3,3,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,0,2,3,1,1,1,5,3,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,2,0,3,1,1,1,3,5,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,2,2,0,1,1,1,3,3,5,5,6,6,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,0,1,1,3,3,4,4,5,5,3,3,4,4,3,3,4,4],
    ![0,4,3,2,3,1,0,1,4,3,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,2,3,3,1,1,0,3,4,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,0,3,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,0,4,4,5,5,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,0,4,6,5,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,0,5,6,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,0,5,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,0,2,2,3,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,0,2,4,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,0,3,4,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,2,0,3,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,2,3,0,2,2,3,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,2,3,3,0,2,4,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,2,3,3,2,0,3,4],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,2,3,3,2,2,0,3],
    ![0,4,2,2,3,1,1,1,3,3,4,4,5,5,2,2,3,3,2,2,3,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem cell_survives : Survives cell :=
  survives_of_rank cell (pivot (n := 20)) cellRank (by decide +kernel)

def completed : SimpleGraph (Fin 7) :=
  drawing ((0,1)::(2,1)::endcapEdges) (by decide)

instance : DecidableRel completed.Adj := by unfold completed; infer_instance

def completedRank : Fin 7 → Fin 7 → ℕ :=
  ![![0,0,1,2,2,3,3],
    ![0,0,2,1,1,2,2],
    ![0,1,0,1,1,2,2],
    ![0,1,2,0,1,3,2],
    ![0,1,2,1,0,2,3],
    ![0,1,2,1,1,0,2],
    ![0,1,2,1,1,2,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem completed_survives : Survives completed :=
  survives_of_rank completed (pivot (n := 5)) completedRank (by decide +kernel)

theorem cap_survives : Survives ((endcap ⊔ edge 2 1) ⊔ edge 0 1) := by
  apply survive_mono completed_survives
  intro i j h
  have hh : (i,j) ∈ (0,1)::(2,1)::endcapEdges ∨ (j,i) ∈ (0,1)::(2,1)::endcapEdges := h
  simp only [List.mem_cons,Prod.mk.injEq] at hh
  rcases hh with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|g)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩|g)
  · exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩)
  · exact .inl (.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩))
  · exact .inl (.inl (.inl g))
  · exact .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,by decide⟩)
  · exact .inl (.inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,by decide⟩))
  · exact .inl (.inl (.inr g))

end FracDenom.Halves
