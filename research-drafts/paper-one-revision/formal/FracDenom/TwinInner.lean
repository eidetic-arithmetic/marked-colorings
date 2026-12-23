/-
The same intersection with a fixed list. A list H takes
exactly the missing portion there and avoids both ends.
-/
import FracDenom.RouteOrder

open Finset
namespace FracDenom.Twin
open Balance Halves Excess Petal Exchange

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m : ℕ}
    {X Y Z H : State Ω k} {rev : Bool}

theorem partition_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : Rounded.inside.holds false m X Y Z) :
    apart Y Z ∧ X.val ⊆ Y.val ∪ Z.val := by
  have e := Rounded.inside_le hn hk p X
  rw [meet,inter_eq_left.mpr (Subset.refl _),X.property] at e
  refine ⟨p.1,inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left ?_)⟩
  rw [X.property,join_count _ p.1]
  exact e

def parts (rev : Bool) := if rev then Rounded.inside.turn else Rounded.inside

theorem parts_rule (rev : Bool) : Sketch (parts rev) 5 := by
  cases rev
  · exact Rounded.inside_rule
  exact Rounded.inside_rule.turn

theorem parts_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : (parts rev).holds false m X Y H) :
    X.val ∩ Y.val = X.val \ H.val := by
  have h : apart Y H ∧ X.val ⊆ Y.val ∪ H.val := by
    cases rev
    · exact partition_le hn hk p
    have a := partition_le hn hk (X := X) (Y := H) (Z := Y) p
    exact ⟨sym _ _ a.1,(by rw [union_comm]; exact a.2)⟩
  ext i
  have a : i ∈ X.val → i ∈ Y.val ∪ H.val := fun u => h.2 u
  have b : i ∈ Y.val → i ∉ H.val := fun u => disjoint_left.mp h.1 u
  simp only [mem_inter,mem_union,mem_sdiff] at a ⊢
  tauto

theorem parts_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : apart Y H) (s : X.val ⊆ Y.val ∪ H.val)
    (h : m ≤ if rev then gap H X else gap Y X) :
    (parts rev).holds true m X Y H := by
  cases rev
  · exact Rounded.inside_fill hn hk d s (by rw [gap_count]; exact h)
  exact Rounded.inside_fill hn hk (sym _ _ d) (by rw [union_comm]; exact s)
    (by rw [gap_count]; exact h)

def same (rev : Bool) := node (parts rev) (parts rev) idle

theorem same_rule (rev : Bool) : Sketch (same rev) 11 :=
  (parts_rule rev).node (parts_rule rev) blank

theorem same_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (p : (same rev).holds false m X Y Z) :
    X.val ∩ Y.val = X.val ∩ Z.val := by
  obtain ⟨H,a,b,_⟩ := p
  exact (parts_le hn hk a).trans (parts_le hn hk b).symm

end FracDenom.Twin
