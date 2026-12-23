/-
After a neighboring transposition fixing a letter, every window missing it avoids an old window containing it.
-/
import FracDenom.ClockComplement

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}

theorem escape (hp : 0 < h) {z : Site h} (hi : j ∉ arc h i) (he : j ≠ z)
    (hz : z = i-1 ∨ z = i+h) :
    ∃ y, j ∈ arc h y ∧ Disjoint (insert z (arc h i)) (arc h y) := by
  have hv {y : Site h} (ha : Disjoint (arc h i) (arc h y))
      (hb : arc h i ∪ arc h y = univ.erase z) :
      j ∈ arc h y ∧ Disjoint (insert z (arc h i)) (arc h y) := by
    have hh := mem_union.mp (show j ∈ arc h i ∪ arc h y by rw [hb]; simp [he])
    refine ⟨hh.resolve_left hi,disjoint_insert_left.mpr ⟨?_,ha⟩⟩
    intro hk
    have hl := mem_union_right (arc h i) hk
    rw [hb] at hl
    exact notMem_erase _ _ hl
  rcases hz with rfl|rfl
  · exact ⟨_,hv ((adjacent hp).mpr (Or.inl rfl)) (complement hp i)⟩
  exact ⟨_,hv ((adjacent hp).mpr (Or.inr (sub_add_cancel ..).symm)) (other_end hp i)⟩

theorem neighbor (hp : 0 < h) (hi : j ∉ arc h i) :
    ∃ y, j ∈ arc h y ∧ Disjoint (arc h i) (arc h y) := by
  have hn : ∃ z, j ≠ z ∧ (z = i-1 ∨ z = i+h) := by
    by_cases hj : j = i-1
    · exact ⟨i+h,hj.symm ▸ (apart_end hp i).symm,Or.inr rfl⟩
    exact ⟨_,hj,Or.inl rfl⟩
  obtain ⟨z,he,hz⟩ := hn
  obtain ⟨y,hy,hd⟩ := escape hp hi he hz
  exact ⟨y,hy,(disjoint_insert_left.mp hd).2⟩

theorem swap_window (hp : 0 < h) (hi : j ∉ arc h i) (hk : k ≠ j) (hk' : k+1 ≠ j) :
    ∃ y, j ∈ arc h y ∧ ∀ w ∈ arc h i, Equiv.swap k (k+1) w ∉ arc h y := by
  by_cases hu : k ∈ arc h i ↔ k+1 ∈ arc h i
  · obtain ⟨y,hy,hd⟩ := neighbor hp hi
    refine ⟨y,hy,fun w hw => disjoint_left.mp hd ?_⟩
    rw [Equiv.swap_apply_def]
    split_ifs with e f
    · exact hu.mp (e ▸ hw)
    · exact hu.mpr (f ▸ hw)
    exact hw
  by_cases hv : k ∈ arc h i
  · have hn : k+1 ∉ arc h i := fun hf => hu (iff_of_true hv hf)
    obtain ⟨y,hy,hd⟩ := escape hp hi hk'.symm (Or.inr (crossing hv hn))
    refine ⟨y,hy,fun w hw => disjoint_left.mp hd ?_⟩
    rw [Equiv.swap_apply_def,mem_insert]
    split_ifs with e f
    · exact Or.inl rfl
    · exact Or.inr hv
    exact Or.inr hw
  have hn : k+1 ∈ arc h i := by_contra fun hf => hu (iff_of_false hv hf)
  obtain ⟨y,hy,hd⟩ := escape hp hi hk.symm (Or.inl (entering hv hn))
  refine ⟨y,hy,fun w hw => disjoint_left.mp hd ?_⟩
  rw [Equiv.swap_apply_def,mem_insert]
  split_ifs with e f
  · exact Or.inr hn
  · exact Or.inl rfl
  exact Or.inr hw

end FracDenom.OddPal
