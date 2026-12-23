/-
Reading the active letters in steps of two turns every active list into a window on the first short cycle.
-/
import FracDenom.ClockLetters

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}

def pivot (h z : ℕ) : Site h → Color h :=
  roll (-(h-1:ℕ):Color h) (-(h-1:ℕ):Color h) 1 2 z

def windowAt (x : Color h) : Active h :=
  ⟨arc (h-1) x, arc_card (by unfold period; omega) _⟩

theorem pivot_maps (hp : 3 ≤ h) (z : ℕ) : Maps (pivot h z) :=
  (single_step hp).maps _ _ _

theorem residue_two {x : Site m} (hn : n < 2*period m) :
    x = (n:Site m) ↔ x.val = n ∨ x.val+period m = n := by
  have := ZMod.val_lt x
  by_cases he : n < period m
  · rw [← (ZMod.val_injective (period m)).eq_iff,ZMod.val_natCast_of_lt he]
    omega
  have hi : (n:Site m) = ↑(n-period m) := by
    rw [Nat.cast_sub (by omega),ZMod.natCast_self,sub_zero]
  rw [hi,← (ZMod.val_injective (period m)).eq_iff,ZMod.val_natCast_of_lt (by omega)]
  omega

theorem pattern (hp : 3 ≤ h) (hd : d < period (h-1)) (hw : m < period h) :
    (∃ t, t < span h d ∧ (m = d+2*t+2 ∨ m+period h = d+2*t+2)) ↔
    (∃ s, s < h-1 ∧ (d = m+1+2*s ∨ d+period (h-1) = m+1+2*s)) := by
  unfold span period at *
  constructor
  · rintro ⟨t,ht,hx|hx⟩
    · exact ⟨h-t-2,by split at ht <;> omega,Or.inr (by split at ht <;> omega)⟩
    exact ⟨h-t-1,by split at ht <;> omega,Or.inl (by split at ht <;> omega)⟩
  rintro ⟨s,hs,hx|hx⟩
  · exact ⟨h-s-1,by split <;> omega,Or.inr (by omega)⟩
  exact ⟨h-s-2,by split <;> omega,Or.inl (by omega)⟩

theorem pivot_iff (z : ℕ) (i : Site h) (x : Color h) :
    x ∈ arc (h-1) (pivot h z i) ↔
      ∃ s : ℕ, s < h-1 ∧ 2*x - (z:Color h) = ↑((phase 1 2 z i).val+1+2*s) := by
  rw [mem_arc]
  refine exists_congr fun s => and_congr_right fun _ => ?_
  unfold pivot roll
  push_cast
  rw [← (inject_two (h-1)).eq_iff]
  have ht := twice (h-1)
  have hu : 2*(-((h-1:ℕ):Color h) + -((h-1:ℕ):Color h)*
      ((z:Color h)+(phase 1 2 z i).val) + s) = (z:Color h) + ((phase 1 2 z i).val + 1 + 2*s) := by
    linear_combination -((z:Color h) + (phase 1 2 z i).val + 1)*ht
  rw [hu,sub_eq_iff_eq_add',eq_comm]

theorem active_letter (hp : 3 ≤ h) (z : ℕ) (i : Site h) (x : Color h) :
    i ∈ tile (z:Site h) (2*x - (z:Color h)).val ↔ x ∈ arc (h-1) (pivot h z i) := by
  have hd := ZMod.val_lt (2*x-(z:Color h))
  have hw := ZMod.val_lt (phase 1 2 z i)
  rw [tile_at,pivot_iff]
  refine Iff.trans ?_ ((pattern hp hd hw).trans ?_)
  · refine exists_congr fun t => and_congr_right fun ht => residue_two ?_
    unfold period span at *
    split at ht <;> omega
  refine exists_congr fun t => and_congr_right fun ht => (residue_two ?_).symm
  unfold period at *; omega

end FracDenom.OddPal
