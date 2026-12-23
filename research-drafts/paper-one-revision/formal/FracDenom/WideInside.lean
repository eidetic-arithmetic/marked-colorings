/-
Cover by two disjoint lists with no restriction on either
part. For equality of intersections, fill a common complement
and, if necessary, interpolate the other two lists first.
-/
import FracDenom.WidePath
import FracDenom.TwinOuter

open Finset
namespace FracDenom.Wide
open Balance Halves Excess Petal Exchange

variable {Ω : Type} [DecidableEq Ω] {k : ℕ} {X Y Z H : State Ω k}

def cover : Rule := ⟨fun _ _ U R W => apart R W ∧ U.val ⊆ R.val ∪ W.val⟩

theorem cover_rule : Sketch cover 149 := by
  refine Scheme.edit ?_ ((path_rule.turn.swap).second (t := .edge) (by decide))
  intro Ω _ _ k m hn hk U R W
  constructor
  · rintro ⟨d,e⟩
    exact ⟨d,((between_iff R W U).mpr e).2⟩
  rintro ⟨d,h⟩
  exact ⟨d,(between_iff R W U).mp ⟨(by rw [disjoint_iff_inter_eq_empty.mp d]; simp),h⟩⟩

theorem portion (d : apart Y H) (s : X.val ⊆ Y.val ∪ H.val) :
    X.val ∩ Y.val = X.val \ H.val := by
  rw [inter_comm]
  exact Twin.portion d s

def inner (r : ℕ) : Rule :=
  ⟨fun p m X Y Z => X.val ∩ Y.val = X.val ∩ Z.val ∧ (p = true → gap Y Z ≤ r*m)⟩

theorem bounded : Sketch (inner 2) 299 := by
  refine Scheme.edit ?_ (cover_rule.node cover_rule blank)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨H,⟨d,u⟩,⟨e,v⟩,_⟩
    exact ⟨(portion d u).trans (portion e v).symm,by simp⟩
  rintro ⟨e,h⟩
  have u : X.val \ Y.val = X.val \ Z.val := by
    ext i
    have f := Finset.ext_iff.mp e i
    simp only [mem_inter,mem_sdiff] at *
    tauto
  have l : X.val \ Y.val ⊆ univ \ (Y.val ∪ Z.val) := by
    intro i a
    have g := (mem_sdiff.mp a).2
    rw [u] at a
    simp [g,(mem_sdiff.mp a).2]
  have v := card_union_add_card_inter Y.val Z.val
  rw [Y.property,Z.property,← meet] at v
  have w := h rfl
  unfold gap at w
  obtain ⟨W,a,b,c⟩ := exists_subsuperset_card_eq l
    ((card_le_card sdiff_subset).trans_eq X.property)
    (by rw [card_sdiff_of_subset (subset_univ _),card_univ]; omega)
  have d := disjoint_union_left.mp (diff_left b)
  have t (A : State Ω k) (j : X.val \ A.val ⊆ W) : X.val ⊆ A.val ∪ W := by
    intro i s
    by_cases g : i ∈ A.val
    · exact mem_union_left _ g
    exact mem_union_right _ (j (mem_sdiff.mpr ⟨s,g⟩))
  exact ⟨⟨W,c⟩,⟨d.1,t Y a⟩,⟨d.2,t Z (u ▸ a)⟩,trivial⟩

theorem interpolate (e : X.val ∩ Y.val = X.val ∩ Z.val) (g : Between Y Z H) :
    X.val ∩ Y.val = X.val ∩ H.val := by
  ext i
  have f := Finset.ext_iff.mp e i
  have u : i ∈ Y.val ∩ Z.val → i ∈ H.val := fun a => g.1 a
  have v : i ∈ H.val → i ∈ Y.val ∪ Z.val := fun a => g.2 a
  simp only [mem_inter,mem_union] at *
  tauto

def same : Rule := ⟨fun _ _ X Y Z => X.val ∩ Y.val = X.val ∩ Z.val⟩

theorem same_rule : Sketch same 599 := by
  refine Scheme.edit ?_ (bounded.via bounded)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨H,⟨u,_⟩,⟨v,_⟩,_⟩
    exact u.trans v
  intro e
  have := short Y Z
  obtain ⟨H,r,a,b⟩ := divide (show gap Y Z = (gap Y Z - m) +
    (gap Y Z - (gap Y Z - m)) by omega)
  have f := interpolate (X := X) e r
  exact ⟨H,⟨f,fun _ => by omega⟩,⟨f.symm.trans e,fun _ => by rw [gap_comm H Z]; omega⟩,trivial⟩

end FracDenom.Wide
