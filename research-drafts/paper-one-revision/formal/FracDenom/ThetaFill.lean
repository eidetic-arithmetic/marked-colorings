/-
The exact extension problem on the four outside lists of one block.
-/
import FracDenom.ThetaRead

open Finset SimpleGraph
namespace FracDenom.Theta

variable {Ω : Type} [DecidableEq Ω] {A B : Finset Ω} {k d t : ℕ}

theorem take_private (ha : k ≤ A.card) (hu : t ≤ (A ∪ B).card) (hb : t ≤ k+B.card) :
    ∃ P ⊆ A, P.card = k ∧ t ≤ (P ∪ B).card := by
  have h := card_sdiff_add_card_inter A B
  have h' := card_union_add_card_inter A B
  obtain ⟨R,hr,hR⟩ := exists_subset_card_eq (show t-B.card ≤ (A \ B).card by omega)
  obtain ⟨P,hp,hP,he⟩ := exists_subsuperset_card_eq (hr.trans sdiff_subset) (by omega) ha
  have h₁ : Disjoint R B := disjoint_left.mpr fun _ hh => (mem_sdiff.mp (hr hh)).2
  have h₂ := card_le_card (union_subset_union hp (Subset.refl B))
  rw [card_union_of_disjoint h₁] at h₂
  exact ⟨P,hP,he,by omega⟩

theorem hubs (ha : k ≤ A.card) (hb : k ≤ B.card) (hu : 2*k ≤ (A ∪ B).card + t) :
    ∃ P ⊆ A, ∃ Q ⊆ B, P.card = k ∧ Q.card = k ∧ (P ∩ Q).card ≤ t := by
  obtain ⟨P,hP,hp,he⟩ := take_private (B := B) (t := 2*k-t) ha (by omega) (by omega)
  rw [union_comm] at he
  obtain ⟨Q,hQ,hq,he'⟩ := take_private hb he (by omega)
  rw [union_comm] at he'
  have := card_union_add_card_inter P Q
  exact ⟨P,hP,Q,hQ,hp,hq,by omega⟩

variable [Fintype Ω]

theorem bridge (hn : Fintype.card Ω = 2*k+d) (hu : (A ∪ B).card ≤ k+d) :
    ∃ M : Finset Ω, M.card = k ∧ Disjoint A M ∧ Disjoint M B := by
  have h := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_univ,hn] at h
  obtain ⟨M,hM,hm⟩ := exists_subset_card_eq (show k ≤ (univ \ (A ∪ B)).card by omega)
  exact ⟨M,hm,disjoint_left.mpr fun _ ha h => (mem_sdiff.mp (hM h)).2 (mem_union_left _ ha),
    disjoint_left.mpr fun _ h hb => (mem_sdiff.mp (hM h)).2 (mem_union_right _ hb)⟩

theorem exchange (hn : Fintype.card Ω = 2*k+d) (ha : A.card = k) (hb : B.card = k)
    (hj : (A ∩ B).card ≤ d+t) :
    ∃ M C : Finset Ω, M.card = k ∧ C.card = k ∧ Disjoint A M ∧ Disjoint M C ∧
      (C ∩ B).card ≤ t := by
  let z := (A ∩ B).card
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_union_add_card_inter A B
  have h₃ := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_univ,hn] at h₃
  obtain ⟨C,hc,hA,hB⟩ := Two.pick (u := z-d) (v := k-z) (w := 0) (t := min z d) A B
    (by omega) (by omega) (Nat.zero_le _) (by omega)
  have h₄ := card_union_add_card_inter A C
  obtain ⟨M,hm,he,hf⟩ := bridge (A := A) (B := C) hn (by omega)
  rw [inter_comm] at hB
  exact ⟨M,C,hm,by omega,he,hf,by omega⟩

theorem five (hn : Fintype.card Ω = 2*k+d) (ha : A.card = k) (hb : B.card = k)
    (hj : (A ∩ B).card ≤ 2*d) :
    ∃ U X W Y : Finset Ω, U.card = k ∧ X.card = k ∧ W.card = k ∧ Y.card = k ∧
      Disjoint A U ∧ Disjoint U X ∧ Disjoint X W ∧ Disjoint W Y ∧ Disjoint Y B := by
  obtain ⟨U,X,hu,hx,h₁,h₂,he⟩ := exchange (t := d) hn ha hb (by omega)
  obtain ⟨W,Y,hw,hy,h₃,h₄,he'⟩ := exchange (t := 0) hn hx hb (by omega)
  exact ⟨U,X,W,Y,hu,hx,hw,hy,h₁,h₂,h₃,h₄,disjoint_iff_inter_eq_empty.mpr
    (card_eq_zero.mp (Nat.eq_zero_of_le_zero he'))⟩

end FracDenom.Theta
