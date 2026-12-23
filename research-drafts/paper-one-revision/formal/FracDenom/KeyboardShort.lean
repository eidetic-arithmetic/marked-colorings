/-
The double with its optional reset. Connectivity below and width, degree, and drawing above.
-/
import FracDenom.KeyboardLists

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed

def shortMaxEdges : List (Fin 13 × Fin 13) := (2,11)::shortEdges

def shortMax : SimpleGraph (Fin 13) := drawing shortMaxEdges (by decide)
instance : DecidableRel shortMax.Adj := by unfold shortMax; infer_instance

theorem short_full : shortMax = short ⊔ edge 2 11 :=
  extend_drawing (E := shortEdges) (by decide)

def shortMaxPos : Fin 13 → ℤ × ℤ :=
  ![(0,0),(36,0),(20,10),(17,2),(11,1),(16,1),(26,5),(27,5),(23,4),(15,4),(14,17),(18,36),(17,21)]

def shortMaxBags : List (List (Fin 13)) :=
  [
    [4,3,5,0],
    [5,3,1,0],
    [6,1,7,8],
    [7,1,2,8],
    [9,3,2,8],
    [8,3,1,2],
    [3,0,1,2],
    [10,2,12,11],
    [12,2,11],
    [11,0,2],
    [2,0,1]]

def shortMaxRun : Face 11 → ℕ × ℕ :=
  ![(0,3),(0,5),(6,10),(0,8),(1,2),(2,2),(4,7),(5,6),(7,8),(8,8),(9,10),(3,10),(10,10)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_plane : IsStraightLineEmbedding (shortMax ⊔ edge 11 10)
    (fun i => intToReal (shortMaxPos i)) := Halves.checked (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_line : Segment (n := 11) shortMax 11 10 4 :=
  segment_of_windows shortMaxRun 10 (E := shortMaxEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_layout : Layout (n := 11) shortMax 11 10 ready used := by
  have hd : ∀ i, checkDegree shortMaxEdges i ≤ 5 := by decide +kernel
  have sp : Span (n := 11) (fun i => intToReal (shortMaxPos i)) (36 : ℤ) :=
    Halves.spans (w := 36) (by decide) rfl rfl (by decide)
  refine ⟨by decide,by decide,fun i => (Seam.degree i).trans (hd i),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    ⟨_,_,short_plane,sp⟩,?_, short_line⟩
  intro V G a b e h
  exact Seam.width e h (B := shortMaxBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

theorem short_rule : Instruction (n := 11) short 2 11 11 10 ready used twice := by
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide,by decide⟩,
    Amplifier.short_intact,by rw [← short_full]; exact short_layout,?_,?_,twice_action⟩
  · unfold Safe; decide
  · unfold Safe; decide

end FracDenom.Keyboard
