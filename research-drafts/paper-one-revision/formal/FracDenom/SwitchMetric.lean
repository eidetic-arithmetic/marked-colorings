/-
Uniform sets with the exchange distance. Two sets share a disjoint
pair of s-sets on 3s+d symbols exactly when their distance is at most d.
-/
import FracDenom.PairSets

open Finset
namespace FracDenom.Switch
variable {Ω : Type} [DecidableEq Ω] {A B C P Q : Finset Ω} {s z d r t : ℕ}

/-- For equal sized sets this is a bound on the number of exchanges. -/
def Close (A B : Finset Ω) (d : ℕ) : Prop := (A \ B).card ≤ d

lemma Close.symm (h : Close A B d) (ha : A.card = s) (hb : B.card = s) : Close B A d := by
  have h1 := card_sdiff_add_card A B
  have h2 := card_sdiff_add_card B A
  rw [union_comm] at h1
  unfold Close at *
  omega

lemma Close.chain (h : Close A B r) (k : Close B C t) : Close A C (r+t) := by
  have sub : A \ C ⊆ (A \ B) ∪ (B \ C) := by
    intro o ho
    simp only [mem_sdiff,mem_union] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add h k))

lemma Close.loss (h : Close A B r) (C : Finset Ω) :
    (C ∩ A).card ≤ (C ∩ B).card + r := by
  have sub : C ∩ A ⊆ (C ∩ B) ∪ (A \ B) := by
    intro o ho
    simp only [mem_sdiff,mem_union,mem_inter] at *
    tauto
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left h _))

lemma Close.union (h : Close A B d) (hb : B.card = s) : (A ∪ B).card ≤ s+d := by
  have := card_sdiff_add_card A B
  unfold Close at h; omega

lemma Close.eq (h : Close A B 0) (ha : A.card = s) (hb : B.card = s) : A = B := by
  exact eq_of_subset_of_card_le (sdiff_eq_empty_iff_subset.mp
    (card_eq_zero.mp (Nat.eq_zero_of_le_zero h))) (hb.trans ha.symm).le

/-- Move towards B by increasing the overlap to z. All new symbols lie in B. -/
lemma toward (ha : A.card = s) (hb : B.card = s) (hl : (A ∩ B).card ≤ z) (hu : z ≤ s) :
    ∃ C : Finset Ω, C.card = s ∧ (C ∩ B).card = z ∧
      Close A C (z - (A ∩ B).card) ∧ C ⊆ A ∪ B := by
  obtain ⟨D,hd,hD,hd'⟩ := exists_subsuperset_card_eq inter_subset_right hl (hu.trans_eq hb.symm)
  have hq := card_sdiff_add_card_inter A B
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq (show s-z ≤ (A \ B).card by omega)
  have hdis : Disjoint E B := sdiff_disjoint.mono_left hE
  have heq : (D ∪ E) ∩ B = D := by
    rw [union_inter_distrib_right,inter_eq_left.mpr hD,disjoint_iff_inter_eq_empty.mp hdis,
      union_empty]
  refine ⟨D ∪ E,?_,(congrArg Finset.card heq).trans hd',?_,union_subset (hD.trans subset_union_right)
    ((hE.trans sdiff_subset).trans subset_union_left)⟩
  · rw [card_union_of_disjoint (hdis.symm.mono_left hD),hd',he]; omega
  · have sub : A \ (D ∪ E) ⊆ (A \ B) \ E := by
      intro o ho
      simp only [mem_sdiff,mem_union,not_or] at ho ⊢
      exact ⟨⟨ho.1, fun h => ho.2.1 (hd (mem_inter.mpr ⟨ho.1,h⟩))⟩,ho.2.2⟩
    apply (card_le_card sub).trans
    have := card_sdiff_add_card_eq_card hE
    omega

lemma middle (ha : A.card = s) (hb : B.card = s) (h : Close A B (r+t)) :
    ∃ C : Finset Ω, C.card = s ∧ Close A C r ∧ Close C B t ∧ C ⊆ A ∪ B := by
  let z := max (s-t) (A ∩ B).card
  have hle : (A ∩ B).card ≤ s := (card_le_card inter_subset_left).trans_eq ha
  have hq := card_sdiff_add_card_inter A B
  have hz : z ≤ s := max_le (Nat.sub_le _ _) hle
  obtain ⟨C,hc,he,hk,hsub⟩ := toward ha hb (le_max_right _ _) hz
  refine ⟨C,hc,?_,?_,hsub⟩
  · unfold Close at *
    unfold z at *
    omega
  · have := card_sdiff_add_card_inter C B
    unfold Close
    unfold z at *
    omega

variable [Fintype Ω]

/-- Move away from B, using fresh symbols outside the two sets. -/
lemma away (ha : A.card = s) (hb : B.card = s) (hn : 3*s ≤ Fintype.card Ω)
    (hz : z ≤ (A ∩ B).card) :
    ∃ C : Finset Ω, C.card = s ∧ (C ∩ B).card = z ∧ Close A C ((A ∩ B).card - z) := by
  obtain ⟨D,hD,hd⟩ := exists_subset_card_eq hz
  let T := A ∪ B
  have hk := card_sdiff_add_card_eq_card (subset_univ T)
  rw [card_univ] at hk
  have hU : T.card + (A ∩ B).card = 2*s := by
    unfold T; rw [card_union_add_card_inter,ha,hb,two_mul]
  obtain ⟨E,hE,he⟩ := exists_subset_card_eq
    (show (A ∩ B).card - z ≤ (univ \ T).card by omega)
  have hdis : Disjoint E T := sdiff_disjoint.mono_left hE
  have hda : D ⊆ A := hD.trans inter_subset_left
  have hdb : D ⊆ B := hD.trans inter_subset_right
  have hq := card_sdiff_add_card_inter A B
  have h0 : Disjoint D (A \ B) := sdiff_disjoint.symm.mono_left hdb
  have h1 : Disjoint (D ∪ (A \ B)) E :=
    hdis.symm.mono_left ((union_subset hda sdiff_subset).trans subset_union_left)
  have h2 : Disjoint E B := hdis.mono_right subset_union_right
  refine ⟨D ∪ (A \ B) ∪ E,?_,?_,?_⟩
  · rw [card_union_of_disjoint h1,card_union_of_disjoint h0,hd,he]; omega
  · rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp h2,union_empty,
      union_inter_distrib_right,inter_eq_left.mpr hdb,disjoint_iff_inter_eq_empty.mp (sdiff_disjoint : Disjoint (A \ B) B),union_empty,hd]
  · have sub : A \ (D ∪ (A \ B) ∪ E) ⊆ (A ∩ B) \ D := by
      intro o ho
      simp only [mem_sdiff,mem_union,mem_inter] at *
      tauto
    apply (card_le_card sub).trans
    rw [card_sdiff_of_subset hD,hd]

lemma adjust (ha : A.card = s) (hb : B.card = s) (hn : 3*s ≤ Fintype.card Ω)
    (hz : z ≤ s) (hl : (A ∩ B).card ≤ z+d) (hu : z ≤ (A ∩ B).card+d) :
    ∃ C : Finset Ω, C.card = s ∧ (C ∩ B).card = z ∧ Close A C d := by
  rcases le_total z (A ∩ B).card with h | h
  · obtain ⟨C,hc,he,hk⟩ := away ha hb hn h
    exact ⟨C,hc,he,le_trans hk (by omega)⟩
  · obtain ⟨C,hc,he,hk,-⟩ := toward ha hb h hz
    exact ⟨C,hc,he,le_trans hk (by omega)⟩

end FracDenom.Switch
