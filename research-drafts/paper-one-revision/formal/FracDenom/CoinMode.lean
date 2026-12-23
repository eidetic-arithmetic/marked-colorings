/-
A triangle stores an exchange distance and an increase in
overlap. In the range used for extensions, no old name from
the anchor is lost during this exchange.
-/
import FracDenom.CoinSwap

open Finset
namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k m : ℕ} {X A B : State Ω k}

structure Mode (m : ℕ) (X A B : State Ω k) : Prop where
  low : m ≤ gap X B
  high : 2*gap X A ≤ k
  len : gap A B ≤ m
  mono : X.val ∩ A.val ⊆ X.val ∩ B.val

theorem gap_add (X A : State Ω k) : gap X A + meet X A = k := by
  have := meet_le X A
  unfold gap; omega

theorem Mode.le (e : Mode m X A B) : gap X B ≤ gap X A :=
  Nat.sub_le_sub_left (card_le_card e.mono) _

theorem Mode.still (e : Mode m X A B) :
    (X.val ∩ (B.val ∩ A.val)).card = meet X A := by
  rw [inter_comm B.val A.val,← inter_assoc,inter_eq_left.mpr (e.mono.trans inter_subset_right)]
  rfl

theorem Mode.new (e : Mode m X A B) :
    (X.val ∩ (B.val \ A.val)).card + meet X A = meet X B := by
  have v := remove X.val B.val (B.val ∩ A.val) inter_subset_left
  rw [show B.val \ (B.val ∩ A.val) = B.val \ A.val by ext; simp,e.still] at v
  exact v

theorem Mode.old (e : Mode m X A B) : Disjoint X.val (A.val \ B.val) :=
  disjoint_left.mpr fun _ g h => (mem_sdiff.mp h).2
    (mem_inter.mp (e.mono (mem_inter.mpr ⟨g,(mem_sdiff.mp h).1⟩))).2

theorem Mode.outside [Fintype Ω] (e : Mode m X A B) :
    (X.val ∩ (univ \ (A.val ∪ B.val))).card = gap X B := by
  have g := remove X.val univ (A.val ∪ B.val) (subset_univ _)
  rw [inter_univ,X.property,inter_union_distrib_left,union_eq_right.mpr e.mono,← meet] at g
  have := gap_add X B
  omega

end FracDenom.Coins
