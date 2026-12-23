/-
Interval endpoints for the two bounded pathwidth constructions.
-/
import FracDenom.AmplifierWindows
import FracDenom.AmplifierPieces

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {n q r : ℕ} {V : Type} {a b : V} {G : SimpleGraph V}
    {H : SimpleGraph (Face n)} {x y : Face n}
variable {l k w : ℕ}

theorem Last.trivial [Fintype V] (G : SimpleGraph V) (a b : V) (h : Fintype.card V ≤ w + 1) :
    Last G a b w := by
  refine ⟨0,⟨fun _ => univ,?_,?_,?_⟩,mem_univ _,mem_univ _⟩
  · exact fun _ _ => card_univ.trans_le h
  · exact fun _ _ _ => ⟨0,le_rfl,mem_univ _,mem_univ _⟩
  · exact fun _ _ _ _ _ _ _ _ _ => mem_univ _

theorem Segment.weaken (h : Segment H x y k) (hk : k ≤ w) : Segment H x y w := by
  obtain ⟨l,d,h1,h2⟩ := h
  exact ⟨l,⟨d.bag,fun i hi => (d.small i hi).trans (Nat.succ_le_succ hk),
    d.holds,d.along⟩,h1,h2⟩

def singleRun : Face 3 → ℕ × ℕ :=
  ![(0,0),(0,2),(1,2),(0,2),(2,2)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_path : Segment (n := 3) single 2 3 4 :=
  segment_of_windows singleRun 2 (E := singleEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def shortRun : Face 11 → ℕ × ℕ :=
  ![(0,3),(0,5),(6,10),(0,8),(1,2),(2,2),(4,7),
    (5,6),(7,8),(8,8),(9,10),(3,10),(10,10)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_path : Segment (n := 11) short 10 11 4 :=
  segment_of_windows shortRun 10 (E := shortEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

def branchedRun : Face 18 → ℕ × ℕ :=
  ![(0,4),(0,6),(11,17),(0,15),(1,2),(2,3),(12,14),
    (13,13),(14,15),(15,15),(8,9),(9,10),(5,10),(7,9),
    (6,8),(3,7),(10,13),(16,17),(4,17),(17,17)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem branched_path : Segment (n := 18) branched 17 18 5 :=
  segment_of_windows branchedRun 17 (E := branchedEdges) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end FracDenom.Amplifier
