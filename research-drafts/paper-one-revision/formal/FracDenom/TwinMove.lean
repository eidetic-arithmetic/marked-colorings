/-
Replace a+b exterior names by a new names in the first anchor
and b new names in the second. The common block is preserved.
-/
import FracDenom.TwinPool

open Finset
namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k m x y a b : ℕ} {X Y T : State Ω k}

theorem Pool.move (hk : k = 3*m) (g : Pool m (x+a) (y+b) X Y T) :
    ∃ U, Pool m x y X Y U ∧ gap T U = a+b := by
  have f := g.left
  have e := g.right
  have s := g.size
  obtain ⟨P,hp,ep⟩ := exists_subset_card_eq
    (show a ≤ (X.val \ T.val).card by rw [gap_count,f]; omega)
  obtain ⟨Q,hq,eq⟩ := exists_subset_card_eq
    (show b ≤ (Y.val \ T.val).card by rw [gap_count,e]; omega)
  obtain ⟨R,hr,er⟩ := exists_subset_card_eq
    (show a+b ≤ (T.val \ (X.val ∪ Y.val)).card by rw [g.external hk]; omega)
  have pt := diff_left hp
  have qt := diff_left hq
  have yp := private_disjoint g.core hp
  have xq := private_disjoint (X := Y) (Y := X) (T := T) (by rw [inter_comm]; exact g.core) hq
  have xp := hp.trans sdiff_subset
  have yq := hq.trans sdiff_subset
  have pq := xq.mono_left xp
  have r := card_sdiff_add_card_eq_card (hr.trans sdiff_subset)
  rw [T.property,er] at r
  let U : State Ω k := ⟨(T.val \ R) ∪ P ∪ Q,by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨qt.mono_left sdiff_subset,pq⟩),
      card_union_of_disjoint (pt.mono_left sdiff_subset),ep,eq]
    omega⟩
  obtain ⟨xr,yr⟩ := off hr
  have c : meet X U = meet X T + a := by
    unfold U
    exact (meet_change xp pt xr xq).trans (by rw [ep])
  have d : meet Y U = meet Y T + b := by
    rw [meet,show U.val = (T.val \ R) ∪ Q ∪ P by
      simp [U,union_assoc,union_comm P Q],meet_change yq qt yr yp,eq]
  have i : T.val ∩ U.val = T.val \ R := by
    change T.val ∩ ((T.val \ R) ∪ P ∪ Q) = _
    rw [inter_union_distrib_left,inter_union_distrib_left,
      disjoint_iff_inter_eq_empty.mp pt,disjoint_iff_inter_eq_empty.mp qt,
      inter_eq_right.mpr sdiff_subset,union_empty,union_empty]
  have h := meet_le X T
  have l := meet_le Y T
  unfold gap at f e
  refine ⟨U,⟨by omega,g.shared,?_,by unfold gap; omega,by unfold gap; omega⟩,?_⟩
  · intro j z
    have u : j ∉ R := fun t => disjoint_left.mp xr (mem_inter.mp z).1 t
    exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨g.core z,u⟩))
  rw [gap,meet,i]
  omega

end FracDenom.Twin
