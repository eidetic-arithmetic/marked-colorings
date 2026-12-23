/-
Explicit width-three decompositions. Lists run from the
last bag back to the first, followed by the implicit pair [0,1].
-/
import FracDenom.SeamWidth
import FracDenom.HalfFrame

open SimpleGraph Finset
namespace FracDenom.Halves
open Seam

def openBags : List (List (Fin 6)) :=
  [[3,4,5],[2,3,4],[0,1,2,3]]

def cellBags : List (List (Fin 22)) :=
  [[19,20,21],[18,19,20],[3,5,18,19],
   [15,16,17],[14,15,16],[2,5,14,15],
   [11,12,13],[10,11,12],[1,4,10,11],
   [1,3,9],[1,2,8],[0,3,7],[0,2,6],
   [0,2,3,5],[1,2,3,4],[0,1,2,3]]

def capBags : List (List (Fin 7)) :=
  [[4,5,6],[3,4,5],[0,2,3,4],[0,1,2]]

theorem begin_width : TreewidthLE (opener ⊔ edge 0 1) 3 :=
  from_list (r := [0,1]) (B := openBags) (by decide) (by decide)
    (check_edges (by decide) (by decide))

variable {V : Type} {a b : V} {G : SimpleGraph V}

set_option maxRecDepth 8000 in
theorem advance_width (e : a ≠ b) (h : TreewidthLE (G ⊔ edge a b) 3) :
    TreewidthLE (attach G e ⊔ edge (link e 20 2) (link e 20 3)) 3 := by
  rw [attach,← plus_edge _ _ _ (by decide : (2 : Fin 22) ≠ 3)]
  exact Seam.width e h (B := cellBags) (by decide +kernel)
    (check_edges (by decide +kernel) (by decide +kernel))

theorem cap_width (e : a ≠ b) (h : TreewidthLE (G ⊔ edge a b) 3) :
    TreewidthLE (finish G e ⊔ edge (link e 5 2) (link e 5 1)) 3 := by
  rw [finish,← plus_edge _ _ _ (by decide : (2 : Fin 7) ≠ 1)]
  exact Seam.width e h (B := capBags) (by decide)
    (check_edges (by decide) (by decide))

end FracDenom.Halves
