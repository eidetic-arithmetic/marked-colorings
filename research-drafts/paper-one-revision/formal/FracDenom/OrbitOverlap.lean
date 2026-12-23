/-
Large intersections bound the signed distance between
anchors. This controls perturbations at two sites.
-/
import FracDenom.OrbitSteps

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}



theorem small_zero {v : ℤ} (he : (v : Site p) = 0)
    (hl : -(p.q:ℤ) < v) (hu : v < p.q) : v = 0 := by
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp he)
  omega

theorem forward {t : ℕ} (ht : t ≤ p.h) (hv : i+t = j) :
    jump i j = t ∧ jump j i = -(t:ℤ) := by
  have hx := p.left.room
  have hj : jump i j = t := by
    rw [jump,← hv,add_sub_cancel_left,ZMod.val_natCast_of_lt (by omega),ite_eq_left ht]
  refine ⟨hj,?_⟩
  rw [← hj]
  apply eq_neg_of_add_eq_zero_left
  have hr : -(p.q:ℤ) < jump j i ∧ jump j i ≤ p.h := by
    have := ZMod.val_lt (i-j)
    unfold jump; split <;> omega
  apply small_zero (p := p)
  · rw [Int.cast_add,jump_cast,jump_cast]; abel
  · omega
  omega

theorem jump_reverse {x : Site p} (hi : x ∈ arc p.h i) (hj : x ∈ arc p.h j) :
    jump j i = -jump i j := by
  obtain ⟨s,hs,he⟩ := mem_arc.mp hi
  obtain ⟨t,ht,hf⟩ := mem_arc.mp hj
  rcases le_total s t with h|h
  · have hv : j+↑(t-s) = i := by rw [Nat.cast_sub h]; linear_combination hf - he
    obtain ⟨ha,hb⟩ := forward (by omega) hv
    omega
  have hv : i+↑(s-t) = j := by rw [Nat.cast_sub h]; linear_combination he - hf
  obtain ⟨ha,hb⟩ := forward (by omega) hv
  omega

theorem right_inter (hi : (j-i).val ≤ p.h) :
    (arc p.h i ∩ arc p.h j).card ≤ p.h-(j-i).val := by
  refine (card_le_card (t := arc (p.h-(j-i).val) j) ?_).trans
    (arc_card (by have := p.left.room; have := p.big; omega) _).le
  intro k hk
  obtain ⟨ha,hb⟩ := mem_inter.mp hk
  obtain ⟨s,hs,he⟩ := mem_arc.mp ha
  obtain ⟨t,ht,rfl⟩ := mem_arc.mp hb
  have hv : i + ↑((j-i).val+t) = j+t := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,← add_assoc,add_sub_cancel]
  have hc := p.left.room
  have hh := Rings.cast_eq (by omega : s < p.q)
    (by omega : (j-i).val+t < p.q)
    (add_left_cancel (he.trans hv.symm))
  exact mem_arc.mpr ⟨t,by omega,rfl⟩

theorem jump_bound (i j : Site p) :
    ((arc p.h i ∩ arc p.h j).card:ℤ)+jump i j ≤ p.h := by
  have hs : (arc p.h i ∩ arc p.h j).card ≤ p.h :=
    (card_le_card inter_subset_left).trans_eq (arc_card (by have := p.left.room; have := p.big; omega) _)
  have ht := ZMod.val_lt (j-i)
  unfold jump
  split
  · have := right_inter (i := i) (j := j) (by assumption)
    omega
  omega

theorem Rep.close (hu : Rep a A) (hv : Rep b B) (h₀ : p.h ≤ (A ∩ B).card+n)
    (ht : (A ∩ B).Nonempty) :
    -(n:ℤ) ≤ jump (anchor a) (anchor b) ∧ jump (anchor a) (anchor b) ≤ n := by
  have hh := card_le_card (inter_subset_inter hu.subset hv.subset)
  have hi := jump_bound (anchor a) (anchor b)
  have hj := jump_bound (anchor b) (anchor a)
  obtain ⟨x,hx⟩ := ht
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  rw [inter_comm,jump_reverse (hu.subset h₁) (hv.subset h₂)] at hj
  omega

end FracDenom.Orbit
