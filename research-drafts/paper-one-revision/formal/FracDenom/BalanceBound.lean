/-
At a fixed price, two consecutive bags implement a lower bound
on twice an intersection. The two input counts are independent.
-/
import FracDenom.DyadLists

open Finset
namespace FracDenom.Balance
open Halves Excess

variable {Ω : Type} [DecidableEq Ω] {k m : ℕ}

structure Add (m : ℕ) (A D U V W E F : State Ω k) : Prop where
  du : 80*m ≤ meet D U
  dv : 64*m ≤ meet D V
  uv : meet U V ≤ 64*m
  fu : 76*m ≤ meet F U
  fv : 84*m ≤ meet F V
  fa : meet F A ≤ 20*m
  ae : apart A E
  ve : apart V E
  we : apart W E

theorem union_count (P Q R : Finset Ω) :
    (P ∩ (Q ∪ R)).card + (P ∩ (Q ∩ R)).card = (P ∩ Q).card + (P ∩ R).card := by
  rw [inter_union_distrib_left,show P ∩ (Q ∩ R) = (P ∩ Q) ∩ (P ∩ R) by ext; simp; tauto]
  exact card_union_add_card_inter ..

theorem move (P Q R : Finset Ω) :
    (P ∩ R).card + (P ∩ Q).card ≤ P.card + (Q ∩ R).card := by
  have h := union_count P Q R
  have h₁ := card_le_card (inter_subset_left (s₁ := P) (s₂ := Q ∪ R))
  have h₂ := card_le_card (inter_subset_right (s₁ := P) (s₂ := Q ∩ R))
  omega

theorem three_counts (D A V U : Finset Ω) :
    (D ∩ A).card + (D ∩ V).card + (U ∩ (A ∪ V)).card + (D ∩ U).card ≤
      2*(D ∩ (A ∪ V)).card + U.card + (A ∩ (U ∩ V)).card := by
  have h₁ := union_count D A V
  have h₃ := card_union_add_card_inter (D ∩ (A ∩ V)) (U ∩ (D ∩ (A ∪ V)))
  have h₄ := card_le_card (union_subset
    (inter_subset_inter (Subset.refl D) (show A ∩ V ⊆ A ∪ V from
      inter_subset_left.trans subset_union_left)) (inter_subset_right (s₁ := U)))
  have h₅ := card_le_card (show (D ∩ (A ∩ V)) ∩ (U ∩ (D ∩ (A ∪ V))) ⊆ A ∩ (U ∩ V)
    by intro o; simp; tauto)
  have h₆ := union_count U D (A ∪ V)
  have h₇ := card_le_card (inter_subset_left (s₁ := U) (s₂ := D ∪ (A ∪ V)))
  rw [inter_comm U D] at h₆
  omega

variable {A D U V W E F : State Ω k}

theorem Add.triple (h : Add m A D U V W E F) (hk : k = 96*m) :
    (A.val ∩ (U.val ∩ V.val)).card ≤ 20*m := by
  have h₁ := union_count F.val U.val V.val
  have h₂ := card_le_card (inter_subset_left (s₁ := F.val) (s₂ := U.val ∪ V.val))
  rw [F.property] at h₂
  have h₃ := move (U.val ∩ V.val) F.val A.val
  rw [inter_comm _ F.val,inter_comm _ A.val] at h₃
  have h₄ := h.uv
  have h₅ := h.fu
  have h₆ := h.fv
  have h₇ := h.fa
  unfold meet at *
  have h₈ := card_le_card (inter_subset_right (s₁ := F.val) (s₂ := U.val ∩ V.val))
  omega

theorem Add.bound [Fintype Ω] (h : Add m A D U V W E F) (hk : k = 96*m)
    (hn : Fintype.card Ω = 256*m) :
    meet A D + meet A U ≤ 2*meet D W + 56*m := by
  have h₁ := three_counts D.val A.val V.val U.val
  have h₂ := union_count U.val A.val V.val
  have h₃ := h.triple hk
  have h₄ := union_count F.val U.val V.val
  have h₅ := card_le_card (inter_subset_left (s₁ := F.val) (s₂ := U.val ∪ V.val))
  have h₆ := card_le_card (inter_subset_right (s₁ := F.val) (s₂ := U.val ∩ V.val))
  have h₇ := h.fu
  have h₈ := h.fv
  have hd := h.du
  have hg := h.dv
  let B := D.val ∩ (A.val ∪ V.val)
  have hB : Disjoint (B ∪ W.val) E.val := disjoint_union_left.mpr
    ⟨(disjoint_union_left.mpr ⟨h.ae,h.ve⟩).mono_left inter_subset_right,h.we⟩
  have hc := card_le_univ ((B ∪ W.val) ∪ E.val)
  rw [card_union_of_disjoint hB,E.property] at hc
  have hw := card_union_add_card_inter B W.val
  rw [W.property] at hw
  have hm := card_le_card (inter_subset_inter (show B ⊆ D.val from inter_subset_left)
    (Subset.refl W.val))
  rw [F.property] at h₅
  rw [U.property,inter_comm D.val A.val] at h₁
  rw [inter_comm U.val A.val,show U.val ∩ (A.val ∩ V.val) = A.val ∩ (U.val ∩ V.val)
    by ext; simp; tauto] at h₂
  unfold B at *
  unfold meet at *
  omega

end FracDenom.Balance
