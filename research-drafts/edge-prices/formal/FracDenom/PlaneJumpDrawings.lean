/-
Straight-line drawings and degree witnesses for the three planar examples.
-/
import FracDenom.PlaneJumpGraphs

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}


open PlanarEmbed

def pos7 : Fin 7 → ℤ × ℤ := ![(0,0),(5,5),(8,2),(8,1),(4,3),(10,0),(6,4)]
def pos8 : Fin 8 → ℤ × ℤ := ![(0,0),(10,1),(5,4),(6,6),(8,3),(7,5),(12,0),(3,2)]
def pos9 : Fin 9 → ℤ × ℤ := ![(0,0),(4,3),(7,6),(14,0),(6,5),(11,1),(8,4),(10,2),(7,7)]

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem plane7 : IsPlanar (seven ⊔ edge 0 1) :=
  ⟨_,Halves.checked (p := pos7) (by decide +kernel)⟩

theorem plane8 : IsPlanar (eightPlane ⊔ edge 0 1) :=
  ⟨_,Halves.checked (p := pos8) (by decide +kernel)⟩

theorem plane9 : IsPlanar (nine ⊔ edge 0 1) :=
  ⟨_,Halves.checked (p := pos9) (by decide +kernel)⟩

theorem plane9_full : IsPlanar (full ⊔ edge 0 1) :=
  ⟨_,Halves.checked (p := pos9) (by decide +kernel)⟩

lemma bound_degree [Fintype V] [DecidableRel G.Adj] (x : V) :
    (G.neighborSet x).ncard = #(univ.filter (G.Adj x)) := by
  have e : G.neighborSet x = (↑(univ.filter (G.Adj x)) : Set V) := by
    ext i
    simp
  rw [e,Set.ncard_coe_finset]

lemma check [Fintype V] [DecidableRel G.Adj] (h : ∀ x, #(univ.filter (G.Adj x)) ≤ d) :
    DegLE G d := fun i => (bound_degree _).le.trans (h i)

local instance joinedDecide [DecidableEq V] [DecidableRel G.Adj] :
    DecidableRel (G ⊔ edge a b).Adj := fun x y => decidable_of_iff
  (G.Adj x y ∨ ((x=a ∧ y=b ∨ x=b ∧ y=a) ∧ x ≠ y))
  (by rw [sup_adj,edge_adj])

theorem degree7 : DegLE (seven ⊔ edge 0 1) 4 := check (by decide +kernel)
theorem degree8 : DegLE (eight ⊔ edge 0 1) 4 := check (by decide +kernel)
theorem degree8p : DegLE (eightPlane ⊔ edge 0 1) 5 := check (by decide +kernel)
theorem degree9 : DegLE (nine ⊔ edge 0 1) 5 := check (by decide +kernel)

theorem terminal8p : ((eightPlane ⊔ edge 0 1).neighborSet 0).ncard = 4 ∧
    ((eightPlane ⊔ edge 0 1).neighborSet 1).ncard = 4 := by
  rw [bound_degree,bound_degree]
  decide +kernel

end FracDenom.PlaneJump
