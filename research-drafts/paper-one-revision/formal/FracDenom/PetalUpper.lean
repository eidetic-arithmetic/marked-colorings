/-
A sum test at the smallest scale. Quotas on the two disjoint
lists total m. The remaining 2m slots fill their complement.
-/
import FracDenom.PetalRoute

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] {m k c d s : ℕ} {A U V H : State Ω k}

theorem upper_sum (h : apart U V) (hk : k = 3*m) (hc : c+d = m)
    (hu : meet H U ≤ c) (hv : meet H V ≤ d) (ha : 4*m ≤ s + meet H A) :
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

theorem upper_fill [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : apart U V) (hc : c+d = m) (hu : c ≤ meet A U) (hv : d ≤ meet A V) :
    ∃ H : State Ω k, meet H U = c ∧ meet H V = d ∧
      meet A U + meet A V + meet H A = 4*m := by
  unfold meet at hu hv
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq hu
  obtain ⟨Q,hq,eq⟩ := exists_subset_card_eq hv
  let R := univ \ (U.val ∪ V.val)
  have hr : R.card = 2*m := by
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

end FracDenom.Petal
