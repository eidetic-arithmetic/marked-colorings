/-
Two elementary tests in a triangle. At equality every prescribed
triple with the disjointness condition extends, even on a named
alphabet. The split in the auxiliary list is fixed in advance.
-/
import FracDenom.BalanceAdd

open Finset
namespace FracDenom.Balance
open Excess Halves

variable {Ω : Type} [DecidableEq Ω] {k m c d s : ℕ} {A U V H : State Ω k}

theorem covered (h : apart U V) (hc : c+d = k) (hu : c ≤ meet H U) (hv : d ≤ meet H V)
    (ha : s ≤ meet H A) : s ≤ meet A U + meet A V := by
  have h₁ := union_count H.val U.val V.val
  rw [disjoint_iff_inter_eq_empty.mp h,inter_empty,card_empty] at h₁
  have h₂ := move H.val (U.val ∪ V.val) A.val
  rw [H.property,inter_comm (U.val ∪ V.val) A.val] at h₂
  have h₃ := union_count A.val U.val V.val
  unfold meet at *
  omega

theorem cover_fill (h : apart U V) (hc : c+d = k)
    (hu : meet A U ≤ c) (hv : meet A V ≤ d) :
    ∃ H : State Ω k, meet H U = c ∧ meet H V = d ∧ meet H A = meet A U + meet A V := by
  unfold meet at hu hv
  obtain ⟨P,h₁,hp,ep⟩ := exists_subsuperset_card_eq inter_subset_right hu
    (show c ≤ U.val.card by rw [U.property]; omega)
  obtain ⟨Q,h₂,hq,eq⟩ := exists_subsuperset_card_eq inter_subset_right hv
    (show d ≤ V.val.card by rw [V.property]; omega)
  have ht : Parts U.val V.val ∅ P Q ∅ :=
    ⟨empty_subset _,subset_sdiff.mpr ⟨hp,h.mono_left hp⟩,
      subset_sdiff.mpr ⟨hq,(show Disjoint U.val V.val from h).symm.mono_left hq⟩,by simp⟩
  obtain ⟨h₃,h₄,h₅,_⟩ := ht.tally
  simp only [pack,empty_union,union_empty,card_empty,zero_add,add_zero] at h₃ h₄ h₅
  refine ⟨⟨P ∪ Q,by omega⟩,h₄.trans ep,h₅.trans eq,?_⟩
  change ((P ∪ Q) ∩ A.val).card = _
  rw [inter_comm,inter_union_distrib_left,
    show A.val ∩ P = A.val ∩ U.val from
      Subset.antisymm (inter_subset_inter (Subset.refl _) hp) (subset_inter inter_subset_left h₁),
    show A.val ∩ Q = A.val ∩ V.val from
      Subset.antisymm (inter_subset_inter (Subset.refl _) hq) (subset_inter inter_subset_left h₂)]
  exact card_union_of_disjoint (h.mono inter_subset_right inter_subset_right)

variable [Fintype Ω]

omit [Fintype Ω] in
theorem uncovered (h : apart U V) (hk : k = 96*m) (hc : c+d = 32*m)
    (hu : meet H U ≤ c) (hv : meet H V ≤ d) (ha : 128*m ≤ s + meet H A) :
    meet A U + meet A V ≤ s := by
  have h₁ := union_count H.val U.val V.val
  have h₂ := union_count A.val U.val V.val
  rw [disjoint_iff_inter_eq_empty.mp h,inter_empty,card_empty] at h₂
  have h₃ := union_count A.val H.val (U.val ∪ V.val)
  have h₄ := card_le_card (inter_subset_left (s₁ := A.val) (s₂ := H.val ∪ (U.val ∪ V.val)))
  have h₅ := card_le_card (inter_subset_right (s₁ := A.val) (s₂ := H.val ∩ (U.val ∪ V.val)))
  rw [A.property] at h₄
  rw [inter_comm A.val H.val] at h₃
  unfold meet at *
  omega

theorem uncover_fill (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (h : apart U V) (hc : c+d = 32*m) (hu : c ≤ meet A U) (hv : d ≤ meet A V) :
    ∃ H : State Ω k, meet H U = c ∧ meet H V = d ∧
      meet A U + meet A V + meet H A = 128*m := by
  unfold meet at hu hv
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq hu
  obtain ⟨Q,hq,eq⟩ := exists_subset_card_eq hv
  let R := univ \ (U.val ∪ V.val)
  have hr : R.card = 64*m := by
    have e := card_sdiff_add_card_eq_card (subset_univ (U.val ∪ V.val))
    rw [card_univ,card_union_of_disjoint h,U.property,V.property] at e
    unfold R; omega
  have hpu := hp.trans inter_subset_right
  have hqv := hq.trans inter_subset_right
  have ht : Parts U.val V.val ∅ P Q R :=
    ⟨empty_subset _,subset_sdiff.mpr ⟨hpu,h.mono_left hpu⟩,
      subset_sdiff.mpr ⟨hqv,(show Disjoint U.val V.val from h).symm.mono_left hqv⟩,
      fun _ h => (mem_sdiff.mp h).2⟩
  obtain ⟨h₃,h₄,h₅,_⟩ := ht.tally
  simp only [pack,empty_union,card_empty,zero_add] at h₃ h₄ h₅
  refine ⟨⟨P ∪ Q ∪ R,by omega⟩,h₄.trans ep,h₅.trans eq,?_⟩
  have ha := union_count A.val U.val V.val
  rw [disjoint_iff_inter_eq_empty.mp h,inter_empty,card_empty] at ha
  have hb := card_sdiff_add_card_inter A.val (U.val ∪ V.val)
  rw [A.property] at hb
  have e : (P ∪ Q ∪ R) ∩ A.val = P ∪ Q ∪ (A.val \ (U.val ∪ V.val)) := by
    rw [union_inter_distrib_right,inter_eq_left.mpr (union_subset
      (hp.trans inter_subset_left) (hq.trans inter_subset_left))]
    congr 1
    ext
    simp [R,and_comm]
  have g : Disjoint (P ∪ Q) (A.val \ (U.val ∪ V.val)) :=
    disjoint_left.mpr fun _ he he' => (mem_sdiff.mp he').2 (union_subset_union hpu hqv he)
  change _ + _ + ((P ∪ Q ∪ R) ∩ A.val).card = _
  rw [e,card_union_of_disjoint g,card_union_of_disjoint (h.mono hpu hqv)]
  unfold meet
  omega

end FracDenom.Balance
