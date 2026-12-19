/-
Parts of an actual palette. No membership of a retained symbol is
changed. The partition bound holds at every ratio.
-/
import FracDenom.FoldBound
import FracDenom.SmallPiece

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom

def atomBound (N : ℕ) := (2^N + 1) * LPBasis.rayBound N

namespace Fold
variable {V Ω : Type} [DecidableEq Ω] {G : SimpleGraph V} {s t u : ℕ}
    {S T : Finset Ω} {f : Fold G Ω s}

def Part (f : Fold G Ω s) (S : Finset Ω) (t : ℕ) : Prop :=
  ∀ v, (S ∩ f.colors v).card = t

lemma Part.empty : f.Part ∅ 0 := fun v => by simp

lemma whole [Fintype Ω] (f : Fold G Ω s) : f.Part univ s := fun v => by simp [size]

lemma Part.le (h : f.Part S t) (v : V) : t ≤ S.card :=
  (h v).symm.trans_le (card_le_card inter_subset_left)

lemma Part.mono (hs : f.Part S t) (ht : f.Part T u) (h : T ⊆ S) (v : V) : u ≤ t :=
  (ht v).symm.trans_le ((card_le_card (inter_subset_inter h Subset.rfl)).trans_eq (hs v))

lemma Part.union (hs : f.Part S t) (ht : f.Part T u) (h : Disjoint S T) :
    f.Part (S ∪ T) (t + u) := by
  intro v
  rw [union_inter_distrib_right,card_union_of_disjoint
    (h.mono inter_subset_left inter_subset_left),hs v,ht v]

lemma Part.sdiff (hs : f.Part S t) (ht : f.Part T u) (h : T ⊆ S) :
    f.Part (S \ T) (t - u) := by
  intro v
  have he : (S \ T) ∩ f.colors v = (S ∩ f.colors v) \ (T ∩ f.colors v) := by
    ext o; simp only [mem_sdiff,mem_inter]; tauto
  rw [he,card_sdiff_of_subset (inter_subset_inter h Subset.rfl),hs v,ht v]

def Part.toFold (h : f.Part S t) : Fold G S t where
  colors v := (f.colors v).subtype (· ∈ S)
  size v := by
    rw [card_subtype,← h v,inter_comm]
    congr 1
  separate v w e := by
    apply Finset.disjoint_left.mpr
    intro o ho ho'
    exact Finset.disjoint_left.mp (f.separate e)
      (show o.1 ∈ f.colors v by simpa using ho) (show o.1 ∈ f.colors w by simpa using ho')

lemma Part.hasFold (h : f.Part S t) : HasFold G t S.card :=
  ⟨S,inferInstance,Fintype.card_coe _,⟨h.toFold⟩⟩

lemma Part.joint_zero [Fintype Ω] (h : f.Part S t) {a b : V} (hz : f.joint a b = 0) :
    h.toFold.joint a b = 0 := by
  apply h.toFold.joint_zero.mpr
  apply Finset.disjoint_left.mpr
  intro o ho ho'
  exact Finset.disjoint_left.mp (f.joint_zero.mp hz)
    (show o.1 ∈ f.colors a by simpa [toFold] using ho)
    (show o.1 ∈ f.colors b by simpa [toFold] using ho')

/-- Partition by disjoint union, indexed by its actual symbols and total order. -/
inductive Split (f : Fold G Ω s) (B : ℕ) : Finset Ω → ℕ → Prop where
  | empty : Split f B ∅ 0
  | step {S T : Finset Ω} {t u : ℕ} (h : Split f B S t) (ht : f.Part T u)
      (hd : Disjoint S T) (hp : 0 < T.card) (hb : T.card ≤ B) : Split f B (S ∪ T) (t+u)

lemma Split.part {B : ℕ} (hs : f.Split B S t) : f.Part S t := by
  induction hs with
  | empty => exact Part.empty
  | step _ ht hd _ _ ih => exact ih.union ht hd

variable [Fintype V] [DecidableEq V] [Fintype Ω]

private def differences (a : V) (v : {v // v ≠ a}) (J : Finset V) : ℤ :=
  (if v.1 ∈ J then 1 else 0) - (if a ∈ J then 1 else 0)

private lemma equal_hits (a : V) (v : {v // v ≠ a}) :
    (∑ o ∈ S, (differences a v (f.cls o) : ℝ)) = 0 ↔
      (S ∩ f.colors v.1).card = (S ∩ f.colors a).card := by
  have he (u : V) : ∑ o ∈ S, (if u ∈ f.cls o then (1:ℝ) else 0) =
      ((S ∩ f.colors u).card : ℝ) := by
    have h : S ∩ f.colors u = S.filter fun o => o ∈ f.colors u := by ext; simp
    rw [h,card_filter]
    simp [mem_cls]
  simp only [differences,Int.cast_sub,Int.cast_ite,Int.cast_one,Int.cast_zero,sum_sub_distrib,
    he,sub_eq_zero,Nat.cast_inj]

lemma Part.small (hs : f.Part S t) (a : V) (hp : 0 < S.card) :
    ∃ T ⊆ S, 0 < T.card ∧ T.card ≤ atomBound (Fintype.card V) ∧ ∃ u, f.Part T u := by
  have hA (i) (j) : differences a i j ^ 2 ≤ 1 := by
    unfold differences
    split <;> split <;> norm_num
  obtain ⟨T,hT,hpos,hb,hbal⟩ := LPBasis.small_piece hA f.cls S hp fun i =>
    (equal_hits (f := f) a i).mpr ((hs i.1).trans (hs a).symm)
  have hc : Fintype.card {v // v ≠ a} + 1 = Fintype.card V := by
    have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
    simp [Fintype.card_subtype_compl (fun v => v = a)]
    omega
  rw [Fintype.card_finset,hc] at hb
  refine ⟨T,hT,hpos,hb,(T ∩ f.colors a).card,fun v => ?_⟩
  by_cases he : v = a
  · rw [he]
  · exact (equal_hits a ⟨v,he⟩).mp (hbal _)

theorem Part.split (hs : f.Part S t) (a : V) :
    f.Split (atomBound (Fintype.card V)) S t := by
  induction S using Finset.strongInductionOn generalizing t with
  | _ S ih =>
    by_cases hp : 0 < S.card
    · obtain ⟨T,hT,hpos,hb,u,ht⟩ := hs.small a hp
      have hsub : S \ T ⊂ S := ssubset_iff_of_subset sdiff_subset |>.mpr (by
        obtain ⟨o,ho⟩ := card_pos.mp hpos
        exact ⟨o,hT ho,fun h => (mem_sdiff.mp h).2 ho⟩)
      have h := Split.step (ih _ hsub (hs.sdiff ht hT)) ht sdiff_disjoint hpos hb
      rwa [sdiff_union_of_subset hT,Nat.sub_add_cancel (hs.mono ht hT a)] at h
    · have h : S = ∅ := card_eq_zero.mp (by omega)
      subst S
      have : t = 0 := by simpa using (hs a).symm
      subst t; exact Split.empty

/-- Every palette is a disjoint union of folds on the original symbols,
with a bound on each part that depends only on the graph order. -/
theorem split_palette (f : Fold G Ω s) (a : V) :
    f.Split (atomBound (Fintype.card V)) univ s := f.whole.split a

end Fold
end FracDenom
