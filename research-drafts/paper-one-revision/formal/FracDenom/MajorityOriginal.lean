/-
The original cube of lists and the support of an individual name.
-/
import FracDenom.MajorityBalls

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}

structure Cube (t : ℕ) (W : I → I → I → Finset Ω) : Prop where
  size : 3 ≤ Fintype.card I
  names : Fintype.card Ω + 2 = Fintype.card I*t + Fintype.card I
  lists : ∀ x y z, (W x y z).card = t
  apart : ∀ ⦃x y z i j k⦄, x ≠ i → y ≠ j → z ≠ k → Disjoint (W x y z) (W i j k)

def trace (W : I → I → I → Finset Ω) (a : Ω) (x y z : I) := a ∈ W x y z

theorem Cube.rot (p : Cube t W) : Cube t (cycle W) where
  size := p.size
  names := p.names
  lists _ _ _ := p.lists _ _ _
  apart _ _ _ _ _ _ h g e := p.apart e h g

theorem Cube.free (p : Cube t W) (m : Marking W) : freeFamily m.M (trace W) := by
  intro a ha
  refine ⟨?_,m.first.2 a ha,?_,?_⟩
  · intro x y z i j k h g
    by_contra! he
    exact Finset.disjoint_left.mp (p.apart he.1 he.2.1 he.2.2) h g
  · intro j
    obtain ⟨x,y,z,h,g⟩ := m.second.2 a ha j
    exact ⟨z,x,y,h,g⟩
  intro k
  obtain ⟨x,y,z,h,g⟩ := m.third.2 a ha k
  exact ⟨y,z,x,h,g⟩

theorem Cube.supplied (p : Cube t W) (m : Marking W) (x y z : I) :
    t ≤ m.pa x + m.rot.pa y + m.rot.rot.pa z + (hit m.M (trace W) x y z).card := by
  have hs : W x y z ⊆ m.P x ∪ m.Q y ∪ m.R z ∪ hit m.M (trace W) x y z := by
    intro a ha
    rcases m.seen x y z a ha with h|h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ h))
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ h))
    · exact mem_union_left _ (mem_union_right _ h)
    exact mem_union_right _ (hit_mem.mpr ⟨h,ha⟩)
  rw [← p.lists x y z]
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))

end FracDenom.Majority
