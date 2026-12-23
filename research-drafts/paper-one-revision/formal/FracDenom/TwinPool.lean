/-
A list stores two nonnegative counts with sum at most m.
Their sum is exactly the number of places outside both anchors.
-/
import FracDenom.TwinChange

open Finset
namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k m x y : ℕ} {X Y T : State Ω k}

structure Pool (m x y : ℕ) (X Y T : State Ω k) : Prop where
  size : x+y ≤ m
  shared : meet X Y = m
  core : X.val ∩ Y.val ⊆ T.val
  left : gap X T = m+x
  right : gap Y T = m+y

theorem Pool.external (hk : k = 3*m) (g : Pool m x y X Y T) :
    (T.val \ (X.val ∪ Y.val)).card = x+y := by
  have l := g.left
  have r := g.right
  have t := meet_le X T
  have u := meet_le Y T
  have a := card_sdiff_add_card_inter T.val (X.val ∪ Y.val)
  rw [T.property,inter_comm,union_inter_distrib_right] at a
  have b := card_union_add_card_inter (X.val ∩ T.val) (Y.val ∩ T.val)
  rw [show (X.val ∩ T.val) ∩ (Y.val ∩ T.val) = X.val ∩ Y.val by
    rw [show (X.val ∩ T.val) ∩ (Y.val ∩ T.val) = (X.val ∩ Y.val) ∩ T.val by ext; simp]
    exact inter_eq_left.mpr g.core,← meet,← meet,← meet,g.shared] at b
  unfold gap at l r
  omega

variable {P Q R : Finset Ω}

theorem private_disjoint (h : X.val ∩ Y.val ⊆ T.val) (hp : P ⊆ X.val \ T.val) :
    Disjoint Y.val P := by
  apply disjoint_left.mpr
  intro i u v
  obtain ⟨s,t⟩ := mem_sdiff.mp (hp v)
  exact t (h (mem_inter.mpr ⟨s,u⟩))

theorem off (hr : R ⊆ T.val \ (X.val ∪ Y.val)) :
    Disjoint X.val R ∧ Disjoint Y.val R :=
  disjoint_union_left.mp (diff_left hr)

theorem meet_change (hp : P ⊆ X.val) (pt : Disjoint T.val P)
    (xt : Disjoint X.val R) (xq : Disjoint X.val Q) :
    (X.val ∩ ((T.val \ R) ∪ P ∪ Q)).card = meet X T + P.card := by
  have e : X.val ∩ (T.val \ R) = X.val ∩ T.val := by
    ext i
    have f : i ∈ X.val → i ∉ R := fun h => disjoint_left.mp xt h
    simp only [mem_inter,mem_sdiff]
    tauto
  rw [inter_union_distrib_left,inter_union_distrib_left,inter_eq_right.mpr hp,
    disjoint_iff_inter_eq_empty.mp xq,union_empty,e,card_union_of_disjoint
      (pt.mono_left inter_subset_right)]
  rfl

end FracDenom.Twin
