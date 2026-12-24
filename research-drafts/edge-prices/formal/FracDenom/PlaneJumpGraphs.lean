/-
The nine positions and four small witnesses.
-/
import FracDenom.NeighborhoodJump
import FracDenom.HalfPlane
import FracDenom.RootDemandDirect

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}


def essential : List (Fin 9 × Fin 9) :=
  [(0,1),(0,3),(0,5),(0,7),(0,8),(1,4),(1,6),(1,7),(1,8),
   (2,3),(2,4),(2,5),(2,6),(3,5),(3,8),(4,6),(4,8),(5,7),(6,7)]

def positions : List (Fin 9 × Fin 9) :=
  (2,7)::(2,8)::(3,6)::(4,5)::essential

def wall : SimpleGraph (Fin 9) := drawing positions (by decide)

instance : DecidableRel wall.Adj := by unfold wall; infer_instance

def sevenEdges : List (Fin 7 × Fin 7) :=
  [(0,3),(0,5),(1,4),(1,6),(2,3),(2,4),(2,5),(2,6),(3,5),(4,6)]

def eightBase : List (Fin 8 × Fin 8) :=
  [(0,3),(0,6),(0,7),(1,4),(1,6),(1,7),(2,3),(2,4),(2,5),(3,5),(3,7),(4,5),(4,7),(5,6)]

def nineEdges : List (Fin 9 × Fin 9) := (2,8)::essential.tail

def seven : SimpleGraph (Fin 7) := drawing sevenEdges (by decide)
def eight : SimpleGraph (Fin 8) := drawing ((2,6)::eightBase) (by decide)
def eightPlane : SimpleGraph (Fin 8) := drawing ((2,7)::eightBase) (by decide)
def nine : SimpleGraph (Fin 9) := drawing nineEdges (by decide)
def full : SimpleGraph (Fin 9) := drawing ((2,7)::nineEdges) (by decide)

instance : DecidableRel seven.Adj := by unfold seven; infer_instance
instance : DecidableRel eight.Adj := by unfold eight; infer_instance
instance : DecidableRel eightPlane.Adj := by unfold eightPlane; infer_instance
instance : DecidableRel nine.Adj := by unfold nine; infer_instance
instance : DecidableRel full.Adj := by unfold full; infer_instance

def colors : Fin 9 → Option (Fin 2) :=
  ![none,none,none,some 0,some 0,some 1,some 1,some 0,some 1]

def smallColors : Fin 7 → Option (Fin 2) :=
  ![none,none,none,some 0,some 0,some 1,some 1]

def middleColors : Fin 8 → Option (Fin 2) :=
  ![none,none,none,some 0,some 0,some 1,some 0,some 1]

end FracDenom.PlaneJump
