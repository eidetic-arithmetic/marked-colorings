/-
Gluing across two edges has one numerical obstruction. For n=2s+d
the two overlaps have to differ by at most d. Each side can have
arbitrary width, and either pair of endpoints may coincide.
-/
import FracDenom.TwoRegions
import FracDenom.PairSets

open SimpleGraph Finset
namespace FracDenom.Two

variable {Ω U : Type} [Fintype Ω] [DecidableEq Ω] [Fintype U] [DecidableEq U]
    {A B : Finset Ω} {C D : Finset U} {s d w : ℕ}

theorem opposite_bound {P Q : Finset Ω}
    (hn : Fintype.card Ω = 2*s+d) (ha : A.card = s) (hb : B.card = s)
    (hp : Disjoint A P) (hq : Disjoint B Q) : (P ∩ Q).card ≤ (A ∩ B).card + d := by
  have hh : Disjoint (A ∪ B) (P ∩ Q) :=
    disjoint_union_left.mpr ⟨hp.mono_right inter_subset_left,hq.mono_right inter_subset_right⟩
  have he := card_le_univ ((A ∪ B) ∪ (P ∩ Q))
  rw [card_union_of_disjoint hh,hn] at he
  have := card_union_add_card_inter A B
  omega

theorem pair_away (hn : Fintype.card Ω = 2*s+d) (ha : A.card = s) (hb : B.card = s)
    (hw : w ≤ s) (hl : w ≤ (A ∩ B).card + d) (hu : (A ∩ B).card ≤ w+d) :
    ∃ P Q : Finset Ω, P.card = s ∧ Q.card = s ∧ (P ∩ Q).card = w ∧
      Disjoint A P ∧ Disjoint B Q := by
  let h := max w (A ∩ B).card
  have hz := card_le_card (inter_subset_left (s₁ := A) (s₂ := B))
  have h₁ := card_sdiff_add_card_inter B A
  rw [inter_comm B] at h₁
  have h₂ := card_union_add_card_inter A B
  have h₃ := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  rw [card_univ,hn] at h₃
  obtain ⟨P,hp,hA,hB⟩ := pick (u := 0) (v := 0) (w := s-h) (t := h) A B
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
  have h₄ := card_sdiff_add_card_inter P B
  rw [inter_comm P] at h₄
  have h₅ := card_union_add_card_inter B P
  have h₆ := card_sdiff_add_card_eq_card (subset_univ (B ∪ P))
  rw [card_univ,hn] at h₆
  obtain ⟨Q,hq,he,hf⟩ := pick (u := 0) (v := 0) (w := w) (t := s-w) B P
    (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
  exact ⟨P,Q,by omega,by omega,by omega,disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp hA),
    disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp he)⟩

theorem two_edges (hn : Fintype.card Ω = 2*s+d) (hn' : Fintype.card U = 2*s+d)
    (ha : A.card = s) (hb : B.card = s) (hc : C.card = s) (hd : D.card = s) :
    (∃ e : U ≃ Ω, Disjoint A (C.map e.toEmbedding) ∧ Disjoint B (D.map e.toEmbedding)) ↔
    (C ∩ D).card ≤ (A ∩ B).card + d ∧ (A ∩ B).card ≤ (C ∩ D).card + d := by
  constructor
  · rintro ⟨e,hp,hq⟩
    have h := opposite_bound hn ha hb hp hq
    have k := opposite_bound hn ((card_map e.toEmbedding).trans hc) ((card_map e.toEmbedding).trans hd) hp.symm hq.symm
    rw [← map_inter,card_map] at h k
    exact ⟨h,k⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨P,Q,hp,hq,he,hA,hB⟩ := pair_away hn ha hb
      ((card_le_card inter_subset_left).trans_eq hc) hl hu
    obtain ⟨e,he,hf⟩ := PairSets.transport (hn'.trans hn.symm) hc hd hp hq he.symm
    exact ⟨e,he.symm ▸ hA,hf.symm ▸ hB⟩

end FracDenom.Two
