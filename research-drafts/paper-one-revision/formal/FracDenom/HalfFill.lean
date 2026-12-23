/-
Fill the two auxiliary lists, then transport either prescribed pair
by a permutation of the symbols.
-/
import FracDenom.HalfTable
import FracDenom.PairSets

open Finset
namespace FracDenom.Halves
open Excess

variable {Ω : Type} [DecidableEq Ω] {a b e k d u v : ℕ}

theorem double_pick {X Y : Finset Ω} (hx : 2*a ≤ X.card) (hy : 2*a ≤ Y.card)
    (hi : a ≤ (X ∩ Y).card + e) :
    ∃ P ⊆ X, ∃ Q ⊆ Y, P.card = 2*a ∧ Q.card = 2*a ∧ (P ∪ Q).card ≤ 3*a+e := by
  obtain ⟨T,ht,hT⟩ := exists_subset_card_eq (show a-e ≤ (X ∩ Y).card by omega)
  obtain ⟨P,hp,hP,h₁⟩ := exists_subsuperset_card_eq (ht.trans inter_subset_left)
    (by omega) hx
  obtain ⟨Q,hq,hQ,h₂⟩ := exists_subsuperset_card_eq (ht.trans inter_subset_right)
    (by omega) hy
  have h₃ := card_le_card (subset_inter hp hq)
  have h₄ := card_union_add_card_inter P Q
  exact ⟨P,hP,Q,hQ,h₁,h₂,by omega⟩

theorem on_exterior [Fintype Ω] (B : State Ω k) {U : Finset Ω}
    (hu : k + U.card ≤ Fintype.card Ω) (hx : b ≤ (B.val \ U).card) :
    ∃ E : State Ω k, Disjoint U E.val ∧ b ≤ meet B E := by
  have h₁ := card_sdiff_add_card_eq_card (subset_univ U)
  rw [card_univ] at h₁
  have h₂ : B.val \ U ⊆ univ \ U := sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  have h₃ : (B.val \ U).card ≤ k := (card_le_card sdiff_subset).trans_eq B.property
  obtain ⟨E,hE,he,hk⟩ := exists_subsuperset_card_eq h₂ h₃ (by omega)
  exact ⟨⟨E,hk⟩,disjoint_left.mpr (fun _ h g => (mem_sdiff.mp (he g)).2 h),
    hx.trans (card_le_card (subset_inter sdiff_subset hE))⟩

theorem fill_f [Fintype Ω] (hn : 2*k ≤ Fintype.card Ω) (hk : k = 3*a+e)
    (A C D : State Ω k) (hc : 2*a ≤ (C.val \ A.val).card)
    (hd : 2*a ≤ (D.val \ A.val).card)
    (hi : a ≤ ((C.val \ A.val) ∩ (D.val \ A.val)).card + e) :
    ∃ F : State Ω k, apart A F ∧ 2*a ≤ meet C F ∧ 2*a ≤ meet D F := by
  obtain ⟨P,hP,Q,hQ,hp,hq,h⟩ := double_pick hc hd hi
  have h₁ := card_sdiff_add_card_eq_card (subset_univ A.val)
  rw [card_univ,A.property] at h₁
  have h₂ : P ∪ Q ⊆ univ \ A.val := union_subset
    (hP.trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))
    (hQ.trans (sdiff_subset_sdiff (subset_univ _) (Subset.refl _)))
  obtain ⟨F,hF,hf,hk'⟩ := exists_subsuperset_card_eq h₂ (show (P ∪ Q).card ≤ k by omega)
    (by omega)
  exact ⟨⟨F,hk'⟩,disjoint_left.mpr (fun _ a b => (mem_sdiff.mp (hf b)).2 a),
    hp.ge.trans (card_le_card (subset_inter (hP.trans sdiff_subset) (subset_union_left.trans hF))),
    hq.ge.trans (card_le_card (subset_inter (hQ.trans sdiff_subset) (subset_union_right.trans hF)))⟩

variable [Fintype Ω]

theorem backward_wide (hn : Fintype.card Ω = 2*k+d) (hk : k = 3*a+e) (hd : d = 2*a+e)
    (hu : u ≤ a ∨ v+2*e ≤ a) (hv : v ≤ a) (hx : u ≤ 2*v+5*e)
    (C D : State Ω k) (hy : meet C D = a+v) :
    ∃ A B, meet A B = a+u ∧ step d A B C D := by
  obtain ⟨A,B,h,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ :=
    table (by omega : Fintype.card Ω = 8*a+3*e) hk hu hv hx C D hy
  obtain ⟨E,hE,h₉⟩ := on_exterior B (by
    have hc := C.property
    have hd' := D.property
    have := card_union_add_card_inter C.val D.val
    unfold meet at hy
    omega) h₈
  obtain ⟨F,hF,h₁₀,h₁₁⟩ := fill_f (by omega) hk A C D h₅ h₆ h₇
  obtain ⟨hc,hd'⟩ := disjoint_union_left.mp hE
  refine ⟨A,B,h,E,F,?_,?_,?_,?_,hc,hd',hF,?_,?_,?_⟩ <;> simp only [near,strong] <;> omega


def rename (π : Ω ≃ Ω) (A : State Ω k) : State Ω k :=
  ⟨A.val.map π.toEmbedding,by rw [card_map,A.property]⟩

omit [Fintype Ω] in
theorem meet_rename (π : Ω ≃ Ω) (A B : State Ω k) :
    meet (rename π A) (rename π B) = meet A B := by
  simp only [meet,rename,← map_inter,card_map]

omit [Fintype Ω] in
theorem transport {A B C D : State Ω k} (π : Ω ≃ Ω) (h : step d A B C D) :
    step d (rename π A) (rename π B) (rename π C) (rename π D) := by
  obtain ⟨E,F,h⟩ := h
  refine ⟨rename π E,rename π F,?_,?_,?_,?_,(disjoint_map _).mpr h.ce,
    (disjoint_map _).mpr h.de,(disjoint_map _).mpr h.af,?_,?_,?_⟩
  all_goals simp only [near,strong,meet_rename]
  exact h.ac
  exact h.ad
  exact h.bc
  exact h.bd
  exact h.be
  exact h.cf
  exact h.df

theorem forward (hn : Fintype.card Ω = 2*k+d) (hk : k = 3*a+e) (hd : d = 2*a+e)
    (hu : u ≤ a) (hv : v ≤ a) (hx : u ≤ 2*v+5*e)
    (A B : State Ω k) (h : meet A B = a+u) :
    ∃ C D, meet C D = a+v ∧ step d A B C D := by
  obtain ⟨C,D,hy⟩ := can_meet (k := k) (show 2*k ≤ Fintype.card Ω by omega)
    (show a+v ≤ k by omega)
  obtain ⟨P,Q,hw,hg⟩ := backward_wide hn hk hd (.inl hu) hv hx C D hy
  obtain ⟨π,hP,hQ⟩ := PairSets.transport rfl P.property Q.property A.property B.property
    (hw.trans h.symm)
  have hi := transport π hg
  rw [show rename π P = A from Subtype.ext hP,show rename π Q = B from Subtype.ext hQ] at hi
  exact ⟨_,_,(meet_rename π C D).trans hy,hi⟩

theorem local_rule (hn : Fintype.card Ω = 2*k+d) (hk : k = 3*a+e) (hd : d = 2*a+e)
    (hu : u ≤ a) (hv : v ≤ a) (C D : State Ω k) (hy : meet C D = a+v) :
    (∃ A B, meet A B = a+u ∧ step d A B C D) ↔ u ≤ 2*v+5*e := by
  refine ⟨?_,fun hx => backward_wide hn hk hd (.inl hu) hv hx C D hy⟩
  rintro ⟨A,B,h,E,F,hg⟩
  have := hg.bound
  omega

theorem backward (hn : Fintype.card Ω = 2*k+d) (hk : k = 3*a+e) (hd : d = 2*a+e)
    (hu : u ≤ a) (hv : v ≤ a) (hx : u ≤ 2*v+5*e)
    (C D : State Ω k) (hy : meet C D = a+v) :
    ∃ A B, meet A B = a+u ∧ step d A B C D :=
  backward_wide hn hk hd (.inl hu) hv hx C D hy

end FracDenom.Halves
