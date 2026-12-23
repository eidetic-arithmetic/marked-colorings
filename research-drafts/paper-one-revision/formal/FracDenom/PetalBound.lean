/-
Three lists have one common part of size m and disjoint remaining
parts. A fourth list lives on two of them. All the pair constraints
are integral already on eight symbols.
-/
import FracDenom.BalanceBound

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] {k m : ℕ}

structure Sum (m : ℕ) (A D U V W E F : State Ω k) : Prop where
  du : m ≤ meet D U
  uv : meet U V ≤ m
  av : meet A V ≤ m
  aw : 2*m ≤ meet A W
  fd : 2*m ≤ meet F D
  fu : apart F U
  fv : apart F V
  ed : apart E D
  ev : apart E V
  ew : apart E W

variable {A D U V W E F : State Ω k}

theorem room (hk : k = 3*m) (fd : 2*m ≤ meet F D) (fu : apart F U) (fv : apart F V) :
    (D.val ∩ (U.val ∪ V.val)).card ≤ m := by
  have h := union_count D.val F.val (U.val ∪ V.val)
  have g := card_le_card (inter_subset_left (s₁ := D.val)
    (s₂ := F.val ∪ (U.val ∪ V.val)))
  rw [D.property] at g
  rw [disjoint_iff_inter_eq_empty.mp (disjoint_union_right.mpr ⟨fu,fv⟩),
    inter_empty,card_empty,inter_comm D.val F.val] at h
  unfold meet at fd
  omega

variable [Fintype Ω]

theorem shared (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ed : apart E D) (ev : apart E V) : m ≤ meet D V := by
  have c := card_le_univ (E.val ∪ (D.val ∪ V.val))
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨ed,ev⟩),E.property] at c
  have s := card_union_add_card_inter D.val V.val
  rw [D.property,V.property] at s
  unfold meet
  omega

theorem inside (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (ed : apart E D) (ev : apart E V) (ew : apart E W) (dv : meet D V ≤ m) :
    W.val ⊆ D.val ∪ V.val := by
  have h : D.val ∪ V.val ⊆ univ \ E.val := subset_sdiff.mpr
    ⟨subset_univ _,(disjoint_union_right.mpr ⟨ed,ev⟩).symm⟩
  have g := card_sdiff_add_card_eq_card (subset_univ E.val)
  rw [card_univ,E.property] at g
  have s := card_union_add_card_inter D.val V.val
  rw [D.property,V.property] at s
  unfold meet at dv
  rw [eq_of_subset_of_card_le h (by omega)]
  exact subset_sdiff.mpr ⟨subset_univ _,(show Disjoint E.val W.val from ew).symm⟩

theorem Sum.common (h : Sum m A D U V W E F)
    (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) :
    D.val ∩ U.val = D.val ∩ V.val ∧ D.val ∩ V.val = U.val ∩ V.val ∧
      meet D V = m ∧ W.val ⊆ D.val ∪ V.val := by
  have r := room hk h.fd h.fu h.fv
  have d := shared hn hk h.ed h.ev
  have du := h.du
  have uv := h.uv
  unfold meet at d du uv
  have e₁ : D.val ∩ U.val = D.val ∩ (U.val ∪ V.val) :=
    eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) subset_union_left) (by omega)
  have e₂ : D.val ∩ V.val = D.val ∩ (U.val ∪ V.val) :=
    eq_of_subset_of_card_le (inter_subset_inter (Subset.refl _) subset_union_right) (by omega)
  have hi : D.val ∩ V.val ⊆ U.val ∩ V.val :=
    subset_inter (by rw [← e₁.trans e₂.symm]; exact inter_subset_right) inter_subset_right
  have dv : meet D V = m := le_antisymm (by unfold meet; rw [e₂]; exact r) d
  exact ⟨e₁.trans e₂.symm,eq_of_subset_of_card_le hi (by omega),dv,
    inside hn hk h.ed h.ev h.ew dv.le⟩

theorem Sum.bound (h : Sum m A D U V W E F) (hn : Fintype.card Ω = 8*m)
    (hk : k = 3*m) : meet A D + meet A U ≤ 2*meet D W := by
  obtain ⟨e₁,e₂,_,hw⟩ := h.common hn hk
  have h₁ := union_count A.val D.val U.val
  have h₂ := union_count A.val D.val V.val
  have h₃ := union_count A.val (D.val ∪ U.val) V.val
  rw [union_inter_distrib_right,← e₂,union_idempotent] at h₃
  rw [e₁] at h₁
  have h₄ := card_le_card (inter_subset_left (s₁ := A.val)
    (s₂ := D.val ∪ U.val ∪ V.val))
  rw [A.property] at h₄
  have h₅ := card_le_card (union_subset (inter_subset_inter (Subset.refl A.val) hw)
    (inter_subset_inter (Subset.refl A.val) (subset_union_left (s₂ := V.val) (s₁ := D.val))))
  have h₆ := card_union_add_card_inter (A.val ∩ W.val) (A.val ∩ D.val)
  have h₇ := card_le_card (inter_subset_inter (inter_subset_right (s₁ := A.val) (s₂ := W.val))
    (inter_subset_right (s₁ := A.val) (s₂ := D.val)))
  rw [inter_comm W.val D.val] at h₇
  have ha := h.av
  have hb := h.aw
  unfold meet at *
  omega

end FracDenom.Petal
