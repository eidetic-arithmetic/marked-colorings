/-
Read and copy a side length at every distance. Use the interior
of one prescribed end and the exterior of the other.
-/
import FracDenom.WideInside

open Finset
namespace FracDenom.Wide
open Balance Halves Excess Petal Exchange

def exterior : Rule := ⟨fun _ _ X Y Z => Y.val \ X.val = Z.val \ X.val⟩

theorem exterior_rule : Sketch exterior 898 := by
  refine Scheme.edit ?_ (cover_rule.turn.swap.node cover_rule.turn.swap same_rule.swap.turn)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨H,⟨d,u⟩,⟨_,v⟩,e⟩
    change Y.val \ X.val = Z.val \ X.val
    rw [← Twin.portion d u,← Twin.portion d v]
    exact e
  intro e
  change Y.val \ X.val = Z.val \ X.val at e
  obtain ⟨H,d,u,_⟩ := Twin.cover_right hn hk X Y
  have v : Z.val ⊆ H.val ∪ X.val := by
    intro i h
    by_cases g : i ∈ X.val
    · exact mem_union_right _ g
    have f : i ∈ Z.val \ X.val := mem_sdiff.mpr ⟨h,g⟩
    rw [← e] at f
    exact u (mem_sdiff.mp f).1
  exact ⟨H,⟨d,u⟩,⟨d,v⟩,show H.val ∩ Y.val = H.val ∩ Z.val by
    rw [Twin.portion d u,Twin.portion d v,e]⟩

def equal : Rule := ⟨fun _ _ X Y Z => gap X Y = gap X Z⟩

theorem equal_rule : Sketch equal 1498 := by
  refine Scheme.edit ?_ (same_rule.via exterior_rule)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,u,v,_⟩
    change X.val ∩ Y.val = X.val ∩ W.val at u
    change W.val \ X.val = Z.val \ X.val at v
    have e : gap X Y = gap X W := by rw [gap,gap,meet,meet,u]
    change gap X Y = gap X Z
    rw [e,gap_comm X W,gap_comm X Z,← gap_count,← gap_count,v]
  intro e
  change gap X Y = gap X Z at e
  have d : Disjoint X.val (Z.val \ X.val) := diff_left (Subset.refl _)
  have p := d.mono_left (inter_subset_left (s₁ := X.val) (s₂ := Y.val))
  have a : meet X Y + gap X Y = k := by have := meet_le X Y; unfold gap; omega
  let W : State Ω k := ⟨(X.val ∩ Y.val) ∪ (Z.val \ X.val), by
    rw [card_union_of_disjoint p,gap_count,gap_comm Z X,← e]
    exact a⟩
  have u : X.val ∩ Y.val = X.val ∩ W.val := by
    rw [show W.val = (X.val ∩ Y.val) ∪ (Z.val \ X.val) from rfl,inter_union_distrib_left,
      inter_eq_right.mpr inter_subset_left,disjoint_iff_inter_eq_empty.mp d,union_empty]
  have v : W.val \ X.val = Z.val \ X.val := by ext; simp [W]; tauto
  exact ⟨W,u,v,trivial⟩

end FracDenom.Wide
