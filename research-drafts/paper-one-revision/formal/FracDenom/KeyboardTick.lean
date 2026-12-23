/-
The variable increment. Connectivity below and width, degree, and drawing above.
-/
import FracDenom.KeyboardLists

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Seam Diagram
variable {V I : Type} {G : SimpleGraph V} {a b : V} {e : I → V × V} {d : a ≠ b}
    {n : ℕ} {H : SimpleGraph (Face n)} {x y u v : Face n}
variable {S : ℕ → Prop} {f : Bool → ℕ → ℕ}
open Theta PlanarEmbed

def tickMaxEdges : List (Fin 8 × Fin 8) := (1,4)::tickEdges

def tickMax : SimpleGraph (Fin 8) := drawing tickMaxEdges (by decide)
instance : DecidableRel tickMax.Adj := by unfold tickMax; infer_instance

theorem tick_full : tickMax = tick ⊔ edge 1 4 :=
  extend_drawing (E := tickEdges) (by decide)

def tickRank : Fin 8 → Fin 8 → ℕ :=
  ![
    ![0,0,1,3,2,1,2,2],
    ![0,0,3,1,2,4,3,3],
    ![0,1,0,1,2,2,3,3],
    ![0,1,2,0,3,2,3,3],
    ![0,1,2,1,0,2,3,3],
    ![0,1,2,1,2,0,3,3],
    ![0,1,2,1,2,2,0,3],
    ![0,1,2,1,2,2,3,0]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem tick_intact : Survives (tick ⊔ edge 0 1) := by
  have e : drawing ((0,1)::tickEdges) (by decide) = tick ⊔ edge 0 1 :=
    extend_drawing (by decide)
  rw [← e]
  exact survives_of_rank _ (Halves.pivot (n := 6)) tickRank (by decide +kernel)

def tickMaxPos : Fin 8 → ℤ × ℤ :=
  ![(0,0),(52,0),(32,16),(26,52),(40,17),(47,6),(43,9),(46,8)]

def tickMaxBags : List (List (Fin 8)) :=
  [
    [2,1,4,3],
    [3,4,0,1],
    [5,1,6,7],
    [6,4,7,1],
    [7,1,4],
    [4,1,0]]

def tickMaxRun : Face 6 → ℕ × ℕ :=
  ![(0,0),(0,5),(5,5),(0,5),(4,5),(1,3),(2,4),(3,4)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem tick_plane : IsStraightLineEmbedding (tickMax ⊔ edge 3 2)
    (fun i => intToReal (tickMaxPos i)) := Halves.checked (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem tick_line : Segment (n := 6) tickMax 3 2 4 :=
  segment_of_windows tickMaxRun 5 (E := tickMaxEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem tick_layout : Layout (n := 6) tickMax 3 2 used ready := by
  have hd : ∀ i, checkDegree tickMaxEdges i ≤ 5 := by decide +kernel
  have sp : Span (n := 6) (fun i => intToReal (tickMaxPos i)) (52 : ℤ) :=
    Halves.spans (w := 52) (by decide) rfl rfl (by decide)
  refine ⟨by decide,by decide,fun i => (Seam.degree i).trans (hd i),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    (Nat.add_le_add_left (Seam.degree _) _).trans (by decide),
    ⟨_,_,tick_plane,sp⟩,?_, tick_line⟩
  intro V G a b e h
  exact Seam.width e h (B := tickMaxBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

theorem tick_rule : Instruction (n := 6) tick 1 4 3 2 used ready shift := by
  refine ⟨by decide,⟨by decide,by decide,by decide,by decide,by decide⟩,
    tick_intact,by rw [← tick_full]; exact tick_layout,?_,?_,shift_action⟩
  · unfold Safe; decide
  · unfold Safe; decide

end FracDenom.Keyboard
