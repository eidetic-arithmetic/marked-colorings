/-
Aligning a specified pair of values forces a lower bound with a common error matrix.
-/
import FracDenom.BlocksRich

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

structure Allowance (P Q : I → ℕ) (m r : ℕ) where
  E : I → I → ℕ
  total : ∑ x, ∑ y, E x y ≤ m
  cell : ∀ x y, r ≤ P x + Q y + E x y

def Marking.pa (m : Marking W) (x : I) := (m.P x).card

theorem Marking.on_line (m : Marking W) (x y : I) {i j : I} (h : i ≠ j)
    (a : Ω) (hi : a ∈ W x y i) (hj : a ∈ W x y j) :
    a ∈ m.P x ∪ m.Q y ∪ m.rich x y := by
  rcases m.seen x y i a hi with he|he|he|he
  · exact mem_union_left _ (mem_union_left _ he)
  · exact mem_union_left _ (mem_union_right _ he)
  · exact (h (m.third.1 i a he j x y hj)).elim
  exact mem_union_right _ (mem_filter.mpr ⟨he,i,j,h,hi,hj⟩)

theorem Cube.pair (p : Cube t d W) (m : Marking W) (x y : I) :
    p.rot.rot.face.r ≤ m.pa x + m.rot.pa y + (m.rich x y).card := by
  let q := p.rot.rot.map 1 1 (Equiv.swap x y)
  have he : q.face.r = p.rot.rot.face.r := by
    have hu : q.face.b = p.rot.rot.face.b := p.rot.rot.permute _ _ _
    have := q.face.split
    have := p.rot.rot.face.split
    omega
  have hh : p.rot.rot.face.r ≤ (m.P x ∪ m.Q y ∪ m.rich x y).card := by
    rw [← he]
    apply q.face.often x ∅ (by simp)
    intro i _ j _ hij a hi hj
    change a ∈ W x (Equiv.swap x y x) i at hi
    change a ∈ W x (Equiv.swap x y x) j at hj
    rw [Equiv.swap_apply_left] at hi hj
    exact m.on_line x y hij a hi hj
  exact hh.trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

def Cube.allowance (p : Cube t d W) (m : Marking W) :
    Allowance m.pa m.rot.pa m.M.card p.rot.rot.face.r :=
  ⟨fun x y => (m.rich x y).card,m.rich_bound p,p.pair m⟩

end FracDenom.Blocks
