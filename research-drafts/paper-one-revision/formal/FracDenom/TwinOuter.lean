/-
Transport on the exterior of a list, by choosing a disjoint
second anchor containing both exterior portions.
-/
import FracDenom.TwinSpace

open Finset
namespace FracDenom.Twin
open Balance Halves Excess Petal Exchange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {X Y Z H : State Ω k}

def outer := node Rounded.inside.turn.swap Rounded.inside.turn.swap (same false).swap.turn

theorem outer_rule : Sketch outer 22 :=
  Rounded.inside_rule.turn.swap.node Rounded.inside_rule.turn.swap (same_rule false).swap.turn

omit [Fintype Ω] in
theorem portion (d : apart H X) (s : Y.val ⊆ H.val ∪ X.val) :
    H.val ∩ Y.val = Y.val \ X.val := by
  ext i
  have e : i ∈ Y.val → i ∈ H.val ∪ X.val := fun f => s f
  have u : i ∈ H.val → i ∉ X.val := fun f => disjoint_left.mp d f
  simp only [mem_inter,mem_union,mem_sdiff] at e ⊢
  tauto

theorem outer_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (g : outer.holds false m X Y Z) : Y.val \ X.val = Z.val \ X.val := by
  obtain ⟨H,h,t,f⟩ := g
  obtain ⟨d,s⟩ := partition_le hn hk h
  have u := (partition_le hn hk t).2
  rw [← portion d s,← portion d u]
  exact same_le hn hk f

theorem cover_right (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (X Y : State Ω k) :
    ∃ H, apart H X ∧ Y.val ⊆ H.val ∪ X.val ∧ meet H Y = gap X Y := by
  have e : Y.val \ X.val ⊆ univ \ X.val :=
    sdiff_subset_sdiff (subset_univ _) (Subset.refl _)
  obtain ⟨R,hr,hs,er⟩ := exists_subsuperset_card_eq e
    (show (Y.val \ X.val).card ≤ k by rw [gap_count]; exact Nat.sub_le ..)
    (by rw [outside hn hk]; omega)
  let H : State Ω k := ⟨R,er⟩
  have d : apart H X := (diff_left hs).symm
  have u : Y.val ⊆ H.val ∪ X.val := by
    intro i t
    by_cases g : i ∈ X.val
    · exact mem_union_right _ g
    exact mem_union_left _ (hr (mem_sdiff.mpr ⟨t,g⟩))
  exact ⟨H,d,u,by rw [meet,portion d u,gap_count,gap_comm]⟩

theorem outer_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (e : Y.val \ X.val = Z.val \ X.val) (g : gap X Y ≤ 2*m) :
    outer.holds true m X Y Z := by
  obtain ⟨H,d,u,h⟩ := cover_right hn hk X Y
  have v : Z.val ⊆ H.val ∪ X.val := by
    intro i t
    by_cases f : i ∈ X.val
    · exact mem_union_right _ f
    have l : i ∈ Z.val \ X.val := mem_sdiff.mpr ⟨t,f⟩
    rw [← e] at l
    exact u (mem_sdiff.mp l).1
  have c : H.val ∩ Y.val = H.val ∩ Z.val := by rw [portion d u,portion d v,e]
  have a : m ≤ gap H Y := by unfold gap; omega
  have b : m ≤ gap H Z := by rw [gap,meet,← c,← meet]; exact a
  refine ⟨H,Rounded.inside_fill hn hk d u (by rwa [gap_count]),
    Rounded.inside_fill hn hk d v (by rwa [gap_count]),same_fill hn hk c ?_ a⟩
  have t : H.val ∪ (Y.val ∪ Z.val) ⊆ H.val ∪ X.val :=
    union_subset subset_union_left (union_subset u v)
  have l := card_le_card (sdiff_subset_sdiff (Subset.refl (univ : Finset Ω)) t)
  rw [Rounded.outside_pair hn hk d] at l
  omega

end FracDenom.Twin
