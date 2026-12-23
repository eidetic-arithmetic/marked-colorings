/-
Large intersections bound the signed distance between
anchors. This controls perturbations at two sites.
-/
import FracDenom.ClockSteps

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site h)}

theorem small_jump (i j : Site h) : -(h:ℤ) ≤ jump i j ∧ jump i j ≤ h := by
  have hh := ZMod.val_lt (j-i)
  have : period h = 2*h+1 := rfl
  unfold jump
  split <;> omega

theorem small_zero {v : ℤ} (he : (v : Site h) = 0)
    (hl : -(period h:ℤ) < v) (hu : v < period h) : v = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)
  omega

theorem jump_reverse (i j : Site h) : jump j i = -jump i j := by
  have hh := small_jump i j
  have hu := small_jump j i
  apply eq_neg_of_add_eq_zero_left
  apply small_zero (h := h)
  · rw [Int.cast_add,jump_cast,jump_cast]; abel
  · unfold period; omega
  unfold period; omega

theorem right_inter (hi : (j-i).val ≤ h) :
    (arc h i ∩ arc h j).card ≤ h-(j-i).val := by
  refine (card_le_card (t := arc (h-(j-i).val) j) ?_).trans
    (arc_card (by unfold period; omega) _).le
  intro k hk
  obtain ⟨ha,hb⟩ := mem_inter.mp hk
  obtain ⟨s,hs,he⟩ := mem_arc.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hb
  have hv : i + ↑((j-i).val+t) = j+t := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,← add_assoc,add_sub_cancel]
  have hc : period h = 2*h+1 := rfl
  have hh := Rings.cast_eq (by omega : s < period h)
    (by omega : (j-i).val+t < period h)
    (add_left_cancel (he.trans hv.symm))
  exact mem_arc.mpr ⟨t,by omega,rfl⟩

theorem jump_bound (i j : Site h) :
    ((arc h i ∩ arc h j).card:ℤ)+jump i j ≤ h := by
  have hs : (arc h i ∩ arc h j).card ≤ h :=
    (card_le_card inter_subset_left).trans_eq (arc_card (by unfold period; omega) _)
  have ht := ZMod.val_lt (j-i)
  unfold jump
  split
  · have := right_inter (i := i) (j := j) (by assumption)
    omega
  omega

theorem Rep.close (hu : Rep a A) (hv : Rep b B) (h₀ : h ≤ (A ∩ B).card+n) :
    -(n:ℤ) ≤ jump (anchor a) (anchor b) ∧ jump (anchor a) (anchor b) ≤ n := by
  have hh := card_le_card (inter_subset_inter hu.subset hv.subset)
  have hi := jump_bound (anchor a) (anchor b)
  have hj := jump_bound (anchor b) (anchor a)
  rw [inter_comm,jump_reverse] at hj
  omega

end FracDenom.OddPal
