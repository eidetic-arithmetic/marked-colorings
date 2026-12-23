/-
After any one deletion the ranks decrease to a common surviving vertex.
-/
import FracDenom.AmplifierPieces
import FracDenom.HalfRank

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam

def startRank : Fin 4 → Fin 4 → ℕ :=
  ![
    ![0,0,1,1],
    ![0,0,1,1],
    ![0,2,0,1],
    ![0,2,1,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem start_intact : Theta.Survives start := by
  exact survives_of_rank start (Halves.pivot (n := 2)) startRank (by decide +kernel)

def singleIn : SimpleGraph (Fin 5) :=
  drawing ((0,1)::singleEdges) (by decide)
instance : DecidableRel singleIn.Adj := by unfold singleIn; infer_instance

def singleRank : Fin 5 → Fin 5 → ℕ :=
  ![
    ![0,0,1,2,1],
    ![0,0,3,1,2],
    ![0,1,0,1,2],
    ![0,1,2,0,2],
    ![0,1,2,1,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_intact : Theta.Survives (single ⊔ edge 0 1) := by
  have h : Theta.Survives singleIn :=
    survives_of_rank singleIn (Halves.pivot (n := 3)) singleRank (by decide +kernel)
  apply survive_mono h
  intro i j e
  rcases e with a|a <;> simp only [List.mem_cons] at a
  · rcases a with he|he
    · cases he; exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩)
    exact .inl (.inl he)
  · rcases a with he|he
    · cases he; exact .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,by decide⟩)
    exact .inl (.inr he)

def shortIn : SimpleGraph (Fin 13) :=
  drawing ((0,1)::shortEdges) (by decide)
instance : DecidableRel shortIn.Adj := by unfold shortIn; infer_instance

def shortRank : Fin 13 → Fin 13 → ℕ :=
  ![
    ![0,0,2,2,2,1,1,1,2,3,3,4,3],
    ![0,0,3,2,1,2,4,4,3,3,3,1,2],
    ![0,1,0,2,1,2,2,2,3,3,3,1,2],
    ![0,1,3,0,1,2,2,2,3,4,3,1,2],
    ![0,1,3,3,0,2,2,2,3,4,3,1,2],
    ![0,1,3,2,1,0,2,2,3,3,3,1,2],
    ![0,1,3,2,1,2,0,2,3,3,3,1,2],
    ![0,1,3,2,1,2,2,0,3,3,3,1,2],
    ![0,1,3,2,1,2,2,2,0,3,3,1,2],
    ![0,1,3,2,1,2,2,2,3,0,3,1,2],
    ![0,1,3,2,1,2,2,2,3,3,0,1,2],
    ![0,1,3,2,1,2,2,2,3,3,4,0,4],
    ![0,1,3,2,1,2,2,2,3,3,4,1,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_intact : Theta.Survives (short ⊔ edge 0 1) := by
  have h : Theta.Survives shortIn :=
    survives_of_rank shortIn (Halves.pivot (n := 11)) shortRank (by decide +kernel)
  apply survive_mono h
  intro i j e
  rcases e with a|a <;> simp only [List.mem_cons] at a
  · rcases a with he|he
    · cases he; exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩)
    exact .inl (.inl he)
  · rcases a with he|he
    · cases he; exact .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,by decide⟩)
    exact .inl (.inr he)

def branchedIn : SimpleGraph (Fin 20) :=
  drawing ((0,1)::branchedEdges) (by decide)
instance : DecidableRel branchedIn.Adj := by unfold branchedIn; infer_instance

def branchedRank : Fin 20 → Fin 20 → ℕ :=
  ![
    ![0,0,4,4,4,3,3,3,4,5,2,2,1,2,1,2,2,5,6,5],
    ![0,0,3,2,1,2,4,4,3,3,5,5,6,4,4,3,5,3,1,2],
    ![0,1,0,2,1,2,4,4,3,3,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,0,1,2,4,4,5,4,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,5,0,4,4,4,5,4,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,0,4,4,3,3,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,0,4,3,3,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,0,3,3,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,0,3,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,0,3,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,0,3,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,0,2,3,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,4,0,3,2,3,5,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,3,2,0,2,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,3,2,4,0,3,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,3,2,3,2,0,3,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,3,2,3,2,3,0,3,1,2],
    ![0,1,3,2,1,2,4,4,3,3,3,3,2,3,2,3,3,0,1,2],
    ![0,1,4,2,1,2,4,4,3,3,3,3,2,3,2,3,3,5,0,5],
    ![0,1,4,2,1,2,4,4,3,3,3,3,2,3,2,3,3,5,1,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem branched_intact : Theta.Survives (branched ⊔ edge 0 1) := by
  have h : Theta.Survives branchedIn :=
    survives_of_rank branchedIn (Halves.pivot (n := 18)) branchedRank (by decide +kernel)
  apply survive_mono h
  intro i j e
  rcases e with a|a <;> simp only [List.mem_cons] at a
  · rcases a with he|he
    · cases he; exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩)
    exact .inl (.inl he)
  · rcases a with he|he
    · cases he; exact .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,by decide⟩)
    exact .inl (.inr he)

end FracDenom.Amplifier
