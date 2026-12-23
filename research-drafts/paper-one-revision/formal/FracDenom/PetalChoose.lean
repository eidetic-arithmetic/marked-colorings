/-
Choose a prescribed number of members of a fixed list inside a
specified region. Disjointness comparisons also follow from this.
-/
import FracDenom.PetalBound

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [DecidableEq Ω] {k m a b c : ℕ} {A S P Q : Finset Ω}

theorem take_in (ha : a ≤ b) (hi : a ≤ (A ∩ S).card)
    (ho : b+(A ∩ S).card ≤ S.card + a) :
    ∃ P ⊆ S, P.card = b ∧ (A ∩ P).card = a := by
  have e := card_sdiff_add_card_inter S A
  rw [inter_comm] at e
  obtain ⟨L,hl,el⟩ := exists_subset_card_eq hi
  obtain ⟨R,hr,er⟩ := exists_subset_card_eq (show b-a ≤ (S \ A).card by omega)
  have h : Disjoint A R := disjoint_left.mpr fun _ i j => (mem_sdiff.mp (hr j)).2 i
  have t := hl.trans inter_subset_left
  refine ⟨L ∪ R,union_subset (hl.trans inter_subset_right) (hr.trans sdiff_subset),?_,?_⟩
  · rw [card_union_of_disjoint (h.mono_left t),el,er]; omega
  rw [inter_union_distrib_left,inter_eq_right.mpr t,disjoint_iff_inter_eq_empty.mp h,
    union_empty,el]

theorem remove (A S P : Finset Ω) (h : P ⊆ S) :
    (A ∩ (S \ P)).card + (A ∩ P).card = (A ∩ S).card := by
  rw [show A ∩ (S \ P) = (A ∩ S) \ (A ∩ P) by ext; simp; tauto]
  exact card_sdiff_add_card_eq_card (inter_subset_inter (Subset.refl _) h)

theorem join_count (A : Finset Ω) (h : Disjoint P Q) :
    (A ∩ (P ∪ Q)).card = (A ∩ P).card + (A ∩ Q).card := by
  rw [inter_union_distrib_left,card_union_of_disjoint
    (h.mono (inter_subset_right (s₁ := A)) (inter_subset_right (s₁ := A)))]

theorem diff_left (h : P ⊆ S \ Q) : Disjoint Q P :=
  disjoint_left.mpr fun _ i j => (mem_sdiff.mp (h j)).2 i

variable [Fintype Ω]

theorem outside (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (X : State Ω k) :
    (univ \ X.val).card = 5*m := by
  have h := card_sdiff_add_card_eq_card (subset_univ X.val)
  rw [card_univ,X.property] at h; omega

theorem neighbor (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (X U : State Ω k) {v : ℕ} (hl : m ≤ meet X U + v) (hh : meet X U + v ≤ 3*m) :
    ∃ V : State Ω k, apart U V ∧ meet X V = v := by
  have h := remove X.val _ _ (subset_univ U.val)
  rw [inter_univ,X.property] at h
  unfold meet at hl hh
  obtain ⟨P,hp,e,f⟩ := take_in (a := v) (b := k) (S := univ \ U.val)
    (A := X.val) (by omega) (by omega) (by rw [outside hn hk]; omega)
  exact ⟨⟨P,e⟩,diff_left hp,f⟩

theorem opposite (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (X Y : State Ω k) (h : meet X Y = m) :
    ∃ E : State Ω k, apart E X ∧ apart E Y ∧ E.val = univ \ (X.val ∪ Y.val) := by
  have e := card_union_add_card_inter X.val Y.val
  rw [X.property,Y.property] at e
  have u := card_sdiff_add_card_eq_card (subset_univ (X.val ∪ Y.val))
  rw [card_univ] at u
  unfold meet at h
  have g := disjoint_union_left.mp (diff_left (Subset.refl (univ \ (X.val ∪ Y.val))))
  exact ⟨⟨_,by exact (show (univ \ (X.val ∪ Y.val)).card = k by omega)⟩,g.1.symm,g.2.symm,rfl⟩

end FracDenom.Petal
