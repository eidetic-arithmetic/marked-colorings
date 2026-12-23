/-
Only one repeated line is available in each direction for a free name.
-/
import FracDenom.MajorityLine
import FracDenom.MajorityCover

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}

noncomputable def stock (M : Finset Ω) (F : Ω → I → I → I → Prop) (i j : I) :=
  M.filter fun a => Repeat (F a) i j

theorem stock_mem : a ∈ stock M F x y ↔ a ∈ M ∧ Repeat (F a) x y := mem_filter

variable (p : freeFamily M F)
include p

theorem stock_dis {u v : I} (ha : a ∈ stock M F x y) (hb : a ∈ stock M F u v) :
    x = u ∧ y = v :=
  (p _ (stock_mem.mp ha).1).single (stock_mem.mp ha).2 (stock_mem.mp hb).2

theorem stock_pair : (↑(X ×ˢ Y) : Set (I × I)).PairwiseDisjoint
    (fun u => stock M F u.1 u.2) := by
  intro x _ y _ h
  apply Finset.disjoint_left.mpr
  intro a hx hy
  have he := stock_dis p hx hy
  exact h (Prod.ext he.1 he.2)

theorem stock_bound (X Y : Finset I) :
    ∑ x ∈ X, ∑ y ∈ Y, (stock M F x y).card ≤ M.card := by
  have hh : (X ×ˢ Y).biUnion (fun u => stock M F u.1 u.2) ⊆ M := by
    intro a h
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp h
    exact (stock_mem.mp hv).1
  have := card_le_card hh
  rwa [card_biUnion (stock_pair p),sum_product] at this

end FracDenom.Majority
