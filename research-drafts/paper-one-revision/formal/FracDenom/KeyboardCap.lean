/-
The two final common neighbors. Connectivity below and width, degree, and drawing above.
-/
import FracDenom.KeyboardLists

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed

def capMaxEdges : List (Fin 4 × Fin 4) := (2,3)::capEdges

def capMax : SimpleGraph (Fin 4) := drawing capMaxEdges (by decide)
instance : DecidableRel capMax.Adj := by unfold capMax; infer_instance

theorem cap_full : capMax = cap ⊔ edge 2 3 :=
  extend_drawing (E := capEdges) (by decide)

def capRank : Fin 4 → Fin 4 → ℕ :=
  ![
    ![0,0,1,1],
    ![0,0,1,1],
    ![0,1,0,1],
    ![0,1,1,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cap_intact : Survives (cap ⊔ edge 0 1) := by
  have e : drawing ((0,1)::capEdges) (by decide) = cap ⊔ edge 0 1 :=
    extend_drawing (by decide)
  rw [← e]
  exact survives_of_rank _ (Halves.pivot (n := 2)) capRank (by decide +kernel)

def capMaxPos : Fin 4 → ℤ × ℤ :=
  ![(0,0),(18,0),(9,12),(9,5)]

def capMaxBags : List (List (Fin 4)) :=
  [
    [2,0,1,3],
    [3,0,1]]

def capMaxRun : Face 2 → ℕ × ℕ :=
  ![(0,1),(0,1),(0,1),(1,1)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cap_plane : IsStraightLineEmbedding (capMax ⊔ edge 0 1)
    (fun i => intToReal (capMaxPos i)) := Halves.checked (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cap_line : Segment (n := 2) capMax 0 1 4 :=
  segment_of_windows capMaxRun 1 (E := capMaxEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem cap_layout : Layout (n := 2) capMax 0 1 ready done := by
  have hd : ∀ i, checkDegree capMaxEdges i ≤ 5 := by decide +kernel
  have sp : Span (n := 2) (fun i => intToReal (capMaxPos i)) (18 : ℤ) :=
    Halves.spans (w := 18) (by decide) rfl rfl (by decide)
  refine ⟨by decide,by decide,fun i => (Seam.degree i).trans (hd i),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    ⟨_,_,cap_plane,sp⟩,?_, cap_line⟩
  intro V G a b e h
  exact Seam.width e h (B := capMaxBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

theorem cap_rule : Instruction (n := 2) cap 2 3 0 1 ready done stop := by
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide,by decide⟩,
    cap_intact,by rw [← cap_full]; exact cap_layout,?_,?_,cap_action⟩
  · unfold Safe; decide
  · unfold Safe; decide

end FracDenom.Keyboard
