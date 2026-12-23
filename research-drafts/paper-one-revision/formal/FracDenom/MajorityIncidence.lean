/-
Incidence counts for a family of supports in a box.
-/
import FracDenom.MajorityBound

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}

noncomputable def hit (M : Finset Ω) (F : Ω → I → I → I → Prop) (i j k : I) :=
  M.filter fun a => F a i j k

theorem hit_mem : a ∈ hit M F x y z ↔ a ∈ M ∧ F a x y z := mem_filter

theorem incidence (M : Finset Ω) (F : Ω → I → I → I → Prop) (X Y Z : Finset I) :
    ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, (hit M F i j k).card =
    ∑ a ∈ M, (cells X Y Z (F a)).card := by
  have he (a : Ω) : (cells X Y Z (F a)).card =
      ∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, if F a i j k then 1 else 0 := by
    simp only [cells,box,card_filter,sum_product]
  simp_rw [he,hit,card_filter]
  rw [sum_comm (s := M)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := M)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]

def freeFamily (M : Finset Ω) (F : Ω → I → I → I → Prop) : Prop :=
  ∀ a ∈ M, Free (F a)

theorem box_incidence [DecidableEq I] (p : freeFamily M F)
    (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (hl : 6 ≤ X.card + Y.card + Z.card) :
    (∑ i ∈ X, ∑ j ∈ Y, ∑ k ∈ Z, (hit M F i j k).card) + M.card * 2 ≤
    M.card * (X.card + Y.card + Z.card) := by
  have hb := sum_le_sum (s := M) (fun a ha => (p a ha).box_bound hx hy hz hl)
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hb
  rw [incidence]
  exact hb

end FracDenom.Majority
