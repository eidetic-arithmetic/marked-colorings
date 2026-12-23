/-
An auxiliary list forces containment in the union of two
disjoint lists. At equality up to m names can be reserved on
one side before choosing the contained list.
-/
import FracDenom.PetalBounds

open Finset
namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m u : ℕ}
    {X U R W : State Ω k}

def inside := side₂₃ .edge (fan .edge (.high 1) .edge)

theorem inside_rule : Sketch inside 5 :=
  (scheme_fan (by decide) (by decide) (by decide)).second (by decide)

theorem outside_pair (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (d : apart R W) :
    (univ \ (R.val ∪ W.val)).card = 2*m := by
  have g := card_sdiff_add_card_eq_card (subset_univ (R.val ∪ W.val))
  rw [card_univ,card_union_of_disjoint d,R.property,W.property] at g
  omega

theorem inside_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (h : inside.holds false m U R W) (X : State Ω k) :
    meet X U ≤ meet X R + meet X W := by
  obtain ⟨d,H,hu,hr,hw⟩ := h
  have e := card_sdiff_add_card_inter H.val (R.val ∪ W.val)
  rw [H.property,join_count _ d,disjoint_iff_inter_eq_empty.mp hw,card_empty] at e
  change (H.val ∩ R.val).card ≤ 1*m at hr
  have eq : H.val \ (R.val ∪ W.val) = univ \ (R.val ∪ W.val) :=
    eq_of_subset_of_card_le (sdiff_subset_sdiff (subset_univ _) (Subset.refl _))
      (by rw [outside_pair hn hk d]; omega)
  have sub : U.val ⊆ R.val ∪ W.val := by
    intro i hi
    by_contra g
    have a : i ∈ univ \ (R.val ∪ W.val) := mem_sdiff.mpr ⟨mem_univ _,g⟩
    rw [← eq] at a
    exact disjoint_left.mp hu (mem_sdiff.mp a).1 hi
  unfold meet
  rw [← join_count _ d]
  exact card_le_card (inter_subset_inter (Subset.refl _) sub)

theorem inside_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : apart R W) (s : U.val ⊆ R.val ∪ W.val) (hr : m ≤ (R.val \ U.val).card) :
    inside.holds true m U R W := by
  obtain ⟨J,hj,ej⟩ := exists_subset_card_eq hr
  let C := univ \ (R.val ∪ W.val)
  have hC : C.card = 2*m := outside_pair hn hk d
  have g : Disjoint (R.val ∪ W.val) C := diff_left (Subset.refl _)
  have h := disjoint_union_left.mp g
  have sj : J ⊆ R.val := hj.trans sdiff_subset
  have hw := disjoint_union_right.mpr
    ⟨(show Disjoint R.val W.val from d).symm.mono_right sj,h.2⟩
  have hu := disjoint_union_right.mpr ⟨diff_left hj,g.mono_left s⟩
  refine ⟨d,⟨J ∪ C,by rw [card_union_of_disjoint (h.1.mono_left sj),ej,hC]; omega⟩,
    hu.symm,?_,hw.symm⟩
  change ((J ∪ C) ∩ R.val).card = 1*m
  rw [union_inter_distrib_right,inter_eq_left.mpr sj,disjoint_iff_inter_eq_empty.mp h.1.symm,
    union_empty,ej,one_mul]

theorem inside_choose (hn : Fintype.card Ω = 8*m) (hk : k = 3*m) (d : apart R W)
    (hr : meet X R ≤ 2*m) (h : u ≤ meet X R + meet X W)
    (g : meet X R + meet X W ≤ u+2*m) :
    ∃ U, meet X U = u ∧ inside.holds true m U R W := by
  have e := card_sdiff_add_card_inter R.val X.val
  rw [R.property,inter_comm] at e
  unfold meet at hr h g
  obtain ⟨J,hj,ej⟩ := exists_subset_card_eq (show m ≤ (R.val \ X.val).card by omega)
  have sj : J ⊆ R.val ∪ W.val := hj.trans (sdiff_subset.trans subset_union_left)
  have ht := Petal.remove X.val _ _ sj
  rw [disjoint_iff_inter_eq_empty.mp (diff_left hj),card_empty,join_count _ d] at ht
  have hs := card_sdiff_add_card_eq_card sj
  rw [ej,card_union_of_disjoint d,R.property,W.property] at hs
  have hh : meet X R + meet X W ≤ k := Halves.room X W d
  unfold meet at hh
  obtain ⟨P,p,f,v⟩ := take_in (a := u) (b := k) (A := X.val)
    (S := (R.val ∪ W.val) \ J) (by omega) (by omega) (by omega)
  refine ⟨⟨P,f⟩,v,inside_fill hn hk d (p.trans sdiff_subset) ?_⟩
  rw [← ej]
  exact card_le_card (subset_sdiff.mpr ⟨hj.trans sdiff_subset,diff_left p⟩)

end FracDenom.Rounded
