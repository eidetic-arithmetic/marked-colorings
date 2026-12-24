/-
Small witnesses simultaneously attaining every distance and the joined value.
-/
import FracDenom.PlaneJumpSharp
import FracDenom.PlaneJumpDrawings

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}


set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem colored7 : Ends seven 0 1 smallColors :=
  ⟨by unfold Proper; decide +kernel,by decide,rfl,rfl⟩

theorem colored8 : Ends eight 0 1 middleColors :=
  ⟨by unfold Proper; decide +kernel,by decide,rfl,rfl⟩

theorem colored8p : Ends eightPlane 0 1 middleColors :=
  ⟨by unfold Proper; decide +kernel,by decide,rfl,rfl⟩

theorem colored9 : Ends nine 0 1 colors :=
  ⟨by unfold Proper; decide +kernel,by decide,rfl,rfl⟩

theorem empty7 : ∀ v, ¬ (seven.Adj 0 v ∧ seven.Adj 1 v) := by decide +kernel

theorem independent8 : Independent eight 0 1 := by unfold Independent; decide +kernel
theorem independent8p : Independent eightPlane 0 1 := by unfold Independent; decide +kernel
theorem independent9 : Independent nine 0 1 := by unfold Independent; decide +kernel

theorem sharp7 : Sharp seven 0 1 2 :=
  sharp colored7 (second colored7 empty7)
    (L := ![2,3,5,4,6]) (D := ![0,0,0,1,1]) (by decide +kernel) (by decide)

theorem sharp8 : Sharp eight 0 1 3 :=
  sharp colored8 (three colored8 independent8 (Or.inl (degree8 0)))
    (L := ![6,5,2,7,3,7,4]) (D := ![0,0,0,1,1,2,2]) (by decide +kernel) (by decide)

theorem sharp8p : Sharp eightPlane 0 1 3 :=
  sharp colored8p (three colored8p independent8p (Or.inl terminal8p.1.le))
    (L := ![6,5,2,7,3,7,4]) (D := ![0,0,1,1,1,2,2]) (by decide +kernel) (by decide)

theorem sharp9 : Sharp nine 0 1 4 :=
  sharp colored9 (four colored9 independent9)
    (L := ![7,5,7,6,8,3,2,8,4]) (D := ![0,0,1,1,2,2,2,3,3]) (by decide +kernel) (by decide)

theorem sharp9_full : Sharp full 0 1 4 := by
  have h : Ends full 0 1 colors :=
    ⟨by unfold Proper; decide +kernel,by decide,rfl,rfl⟩
  exact sharp h (four h (by unfold Independent; decide +kernel))
    (L := ![7,5,7,6,8,3,2,8,4]) (D := ![0,0,1,1,2,2,2,3,3]) (by decide +kernel) (by decide)

end FracDenom.PlaneJump
