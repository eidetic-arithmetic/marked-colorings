/-
The two input vertices share a bag. The output edge is included in each decomposition.
-/
import FracDenom.AmplifierPieces
import FracDenom.SeamWidth

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam

def singleBags : List (List (Fin 5)) :=
  [
    [2,1,4,3],
    [4,1,3],
    [3,0,1]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem single_width {V : Type} {G : SimpleGraph V} {a b : V} (e : a ≠ b)
    (h : TreewidthLE (G ⊔ edge a b) 3) :
    TreewidthLE (graph G e (n := 3) (single ⊔ edge 2 3)) 3 :=
  Seam.width e h (B := singleBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

def shortBags : List (List (Fin 13)) :=
  [
    [4,3,5,0],
    [5,1,3,0],
    [6,1,7,8],
    [7,1,2,8],
    [9,2,3,8],
    [8,1,2,3],
    [3,0,1,2],
    [10,2,12,11],
    [12,2,11],
    [11,0,2],
    [2,0,1]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem short_width {V : Type} {G : SimpleGraph V} {a b : V} (e : a ≠ b)
    (h : TreewidthLE (G ⊔ edge a b) 3) :
    TreewidthLE (graph G e (n := 11) (short ⊔ edge 10 11)) 3 :=
  Seam.width e h (B := shortBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

def branchedBags : List (List (Fin 20)) :=
  [
    [4,3,5,0],
    [5,3,15,0],
    [6,16,7,8],
    [7,2,16,8],
    [9,2,3,8],
    [8,2,3,16],
    [17,2,19,18],
    [19,2,18],
    [18,0,2],
    [2,16,3,0],
    [3,0,15,16],
    [10,11,12,13,14],
    [11,12,13,16,14],
    [12,1,16,13,14],
    [13,14,15,16,1],
    [14,1,15,16],
    [15,0,1,16],
    [16,0,1]]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem branched_width {V : Type} {G : SimpleGraph V} {a b : V} (e : a ≠ b)
    (h : TreewidthLE (G ⊔ edge a b) 4) :
    TreewidthLE (graph G e (n := 18) (branched ⊔ edge 17 18)) 4 :=
  Seam.width e h (B := branchedBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

end FracDenom.Amplifier
