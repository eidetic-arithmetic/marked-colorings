/-
The amount of unused space needed to compare the portions
inside an anchor. There are two orientations of the containment
test, depending on which side has at least m spare symbols.
-/
import FracDenom.TwinInner

open Finset
namespace FracDenom.Twin
open Balance Halves Excess Petal Exchange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {X Y Z : State Ω k} {rev : Bool}

theorem same_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : X.val ∩ Y.val = X.val ∩ Z.val)
    (ho : meet X Y ≤ (univ \ (X.val ∪ (Y.val ∪ Z.val))).card)
    (hr : m ≤ if rev then meet X Y else gap X Y) :
    (same rev).holds true m X Y Z := by
  obtain ⟨Q,hq,eq⟩ := exists_subset_card_eq ho
  have d := disjoint_union_left.mp (diff_left hq)
  have e := disjoint_union_left.mp d.2
  have v := d.1.mono_left (sdiff_subset (s := X.val) (t := Y.val))
  have t := card_sdiff_add_card_inter X.val Y.val
  rw [X.property,← meet] at t
  let H : State Ω k := ⟨(X.val \ Y.val) ∪ Q,by rw [card_union_of_disjoint v,eq,t]⟩
  have u : gap H X = meet X Y := by
    rw [← gap_count,show H.val \ X.val = Q from ?_,eq]
    ext i
    have g : i ∈ Q → i ∉ X.val := fun r => disjoint_left.mp d.1.symm r
    simp only [H,mem_sdiff,mem_union]
    tauto
  have a : X.val \ Y.val = X.val \ Z.val := by
    ext i
    have f := Finset.ext_iff.mp h i
    simp only [mem_inter,mem_sdiff] at *
    tauto
  have sy : X.val ⊆ Y.val ∪ H.val := by
    intro i f
    simp only [H,mem_union,mem_sdiff]
    tauto
  have sz : X.val ⊆ Z.val ∪ H.val := by
    intro i f
    simp only [H,a,mem_union,mem_sdiff]
    tauto
  have dy : apart Y H := disjoint_union_right.mpr ⟨diff_left (Subset.refl _),e.1⟩
  have dz : apart Z H := by
    change Disjoint Z.val ((X.val \ Y.val) ∪ Q)
    rw [a]
    exact disjoint_union_right.mpr ⟨diff_left (Subset.refl _),e.2⟩
  have l : gap X Z = gap X Y := by rw [← gap_count,← gap_count,a]
  refine ⟨H,parts_fill hn hk dy sy ?_,parts_fill hn hk dz sz ?_,trivial⟩
  · rwa [u,gap_comm Y X]
  rwa [u,gap_comm Z X,l]

theorem unused (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : meet X Y = meet X Z) (l : gap X Y ≤ 2*m) :
    meet X Y ≤ (univ \ (X.val ∪ (Y.val ∪ Z.val))).card := by
  have t : X.val ∪ (Y.val ∪ Z.val) ⊆ (X.val ∪ Y.val) ∪ (Z.val \ X.val) := by
    intro i g
    simp only [mem_union,mem_sdiff] at g ⊢
    tauto
  have u := (card_le_card t).trans (card_union_le _ _)
  rw [gap_count,gap_comm Z X,gap,← h] at u
  have v := card_sdiff_add_card_eq_card (subset_univ (X.val ∪ (Y.val ∪ Z.val)))
  rw [card_univ] at v
  have e := card_union_add_card_inter X.val Y.val
  rw [X.property,Y.property,← meet] at e
  unfold gap at l
  omega

theorem inner_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : X.val ∩ Y.val = X.val ∩ Z.val) (l : gap X Y ≤ 2*m) :
    (same true).holds true m X Y Z := by
  have e : meet X Y = meet X Z := congrArg card h
  refine same_fill hn hk h (unused hn hk e l) ?_
  change m ≤ meet X Y
  unfold gap at l
  omega

end FracDenom.Twin
