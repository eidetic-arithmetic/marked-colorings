/-
The starting diamond and the three insertions. Each insertion ends with the same three new vertices.
-/
import FracDenom.AmplifierSplit
import FracDenom.SeamList

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam

def startEdges : List (Fin 4 × Fin 4) :=
  [(2,3),(0,2),(0,3),(1,2),(1,3)]

def start : SimpleGraph (Fin 4) := drawing startEdges (by decide)
instance : DecidableRel start.Adj := by unfold start; infer_instance

def singleEdges : List (Fin 5 × Fin 5) :=
  [(1,2),(1,4),(2,4),(3,4),(3,0)]

def single : SimpleGraph (Fin 5) := drawing singleEdges (by decide)
instance : DecidableRel single.Adj := by unfold single; infer_instance

def shortEdges : List (Fin 13 × Fin 13) :=
  [(3,4),(3,5),(4,5),(0,4),(1,5),(1,6),(1,7),(6,7),(2,7),
   (3,8),(3,9),(8,9),(6,8),(2,9),(2,10),(2,12),(10,12),(11,12),
   (11,0)]

def short : SimpleGraph (Fin 13) := drawing shortEdges (by decide)
instance : DecidableRel short.Adj := by unfold short; infer_instance

def branchedEdges : List (Fin 20 × Fin 20) :=
  [(10,11),(10,12),(11,12),(10,13),(10,14),(13,14),(13,15),(14,15),(11,13),
   (14,1),(12,1),(11,16),(12,16),(3,4),(3,5),(4,5),(0,4),(15,5),
   (16,6),(16,7),(6,7),(2,7),(3,8),(3,9),(8,9),(6,8),(2,9),
   (2,17),(2,19),(17,19),(18,19),(18,0)]

def branched : SimpleGraph (Fin 20) := drawing branchedEdges (by decide)
instance : DecidableRel branched.Adj := by unfold branched; infer_instance

end FracDenom.Amplifier
