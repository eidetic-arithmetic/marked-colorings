/-
The optional unit step. Connectivity below and width, degree, and drawing above.
-/
import FracDenom.KeyboardLists

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed

def singleMaxEdges : List (Fin 5 × Fin 5) := (1,3)::singleEdges

def singleMax : SimpleGraph (Fin 5) := drawing singleMaxEdges (by decide)
instance : DecidableRel singleMax.Adj := by unfold singleMax; infer_instance

theorem single_full : singleMax = single ⊔ edge 1 3 :=
  extend_drawing (E := singleEdges) (by decide)

def singleMaxPos : Fin 5 → ℤ × ℤ :=
  ![(0,0),(10,0),(5,4),(5,10),(7,5)]

def singleMaxBags : List (List (Fin 5)) :=
  [
    [2,1,4,3],
    [4,1,3],
    [3,1,0]]

def singleMaxRun : Face 3 → ℕ × ℕ :=
  ![(0,0),(0,2),(1,2),(0,2),(2,2)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_plane : IsStraightLineEmbedding (singleMax ⊔ edge 3 2)
    (fun i => intToReal (singleMaxPos i)) := Halves.checked (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_line : Segment (n := 3) singleMax 3 2 4 :=
  segment_of_windows singleMaxRun 2 (E := singleMaxEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_layout : Layout (n := 3) singleMax 3 2 ready used := by
  have hd : ∀ i, checkDegree singleMaxEdges i ≤ 5 := by decide +kernel
  have sp : Span (n := 3) (fun i => intToReal (singleMaxPos i)) (10 : ℤ) :=
    Halves.spans (w := 10) (by decide) rfl rfl (by decide)
  refine ⟨by decide,by decide,fun i => (Seam.degree i).trans (hd i),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    ⟨_,_,single_plane,sp⟩,?_, single_line⟩
  intro V G a b e h
  exact Seam.width e h (B := singleMaxBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

theorem single_rule : Instruction (n := 3) single 1 3 3 2 ready used unit := by
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide,by decide⟩,
    Amplifier.single_intact,by rw [← single_full]; exact single_layout,?_,?_,unit_action⟩
  · unfold Safe; decide
  · unfold Safe; decide

end FracDenom.Keyboard
