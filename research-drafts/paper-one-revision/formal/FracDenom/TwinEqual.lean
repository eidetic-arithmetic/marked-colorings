/-
Equality of two distances on a triangle. The two end lists
need have no common names beyond what their counts require.
-/
import FracDenom.TwinOuter

open Finset
namespace FracDenom.Twin
open Balance Halves Excess Petal Exchange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {X Y Z : State Ω k}

def equal := via (same true) outer

theorem equal_rule : Sketch equal 34 := (same_rule true).via outer_rule

theorem equal_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : equal.holds false m X Y Z) : gap X Y = gap X Z := by
  obtain ⟨W,a,b,_⟩ := p
  have e : gap X Y = gap X W := by rw [gap,gap,meet,meet,same_le hn hk a]
  rw [e,gap_comm X W,gap_comm X Z,← gap_count,← gap_count,outer_le hn hk b]

theorem equal_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (e : gap X Y = gap X Z) (h : gap X Y ≤ 2*m) :
    equal.holds true m X Y Z := by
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
  refine ⟨W,inner_fill hn hk u h,outer_fill hn hk v ?_,trivial⟩
  rwa [gap_comm,← gap_count,v,gap_count,gap_comm,← e]

end FracDenom.Twin
