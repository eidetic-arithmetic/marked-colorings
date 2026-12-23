/-
A winding trace takes both membership values at every site. Count its visits with the timing lemma.
-/
import FracDenom.ClockParallel

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site h)}
variable {F G : ℕ → Finset (Site h)}

theorem Rep.start (v : Rep a A) (hp : 2 ≤ h) : anchor a ∈ A := by
  cases v with
  | large => exact self_mem (by omega) _
  | small => exact self_mem (by omega) _
  | inner _ _ _ hl _ => exact mem_erase.mpr ⟨Ne.symm hl,self_mem (by omega) _⟩

def level (i j : Site h) : ℤ := (j-i).val

theorem cut (s : -1 ≤ jump j k ∧ jump j k ≤ 1) (u : j ≠ i) (v : k ≠ i) :
    jump j k = level i k - level i j := by
  have ha := ZMod.val_lt (j-i)
  have hb := ZMod.val_lt (k-i)
  have hc : (j-i).val ≠ 0 := fun e => u (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (_-i),e,Nat.cast_zero]))
  have hd : (k-i).val ≠ 0 := fun e => v (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (_-i),e,Nat.cast_zero]))
  apply sub_eq_zero.mp
  apply small_zero (h := h)
  · simp only [Int.cast_sub,jump_cast,level,Int.cast_natCast,ZMod.natCast_zmod_val]; abel
  · unfold level; omega
  unfold level; omega

theorem Motion.visits (u : Motion F) (he : F n = F 0)
    (hw : wind (read ∘ F) n ≠ 0) (i : Site h) : ∃ z, read (F z) = i := by
  by_contra! hn
  apply hw
  unfold wind
  simp only [Function.comp_apply]
  simp_rw [fun z => cut (u.one z) (hn z) (hn (z+1))]
  rw [sum_range_sub (fun z => level i (read (F z))),he,sub_self]

theorem Motion.varies (u : Motion F) (he : F n = F 0)
    (hw : wind (read ∘ F) n ≠ 0) (i : Site h) : (∃ z, i ∈ F z) ∧ ∃ z, i ∉ F z := by
  have hv (j : Site h) : ∃ z, j ∈ F z := by
    obtain ⟨z,hz⟩ := u.visits he hw j
    exact ⟨z,hz ▸ ((u.active hw).2 z).rep.start (le_trans (by decide) u.wide)⟩
  obtain ⟨z,hz⟩ := hv (i-h)
  exact ⟨hv _,z,by simpa using (u.rich z).clear _ hz⟩

theorem Motion.total (u : Motion F) (p : Pace h d) (hn : n = period h*(period h-2*d))
    (he : F n = F 0) (hw : wind (read ∘ F) n ≠ 0)
    (hm : ∀ z, ∃ i, AtMost i (F z) (F (z+1)) ∧ phase d c z i = 0) :
    (∑ z ∈ range n, (F z).card) + period h*d = n*h := by
  have hv : Walk d c (state ∘ F) := by
    intro z
    obtain ⟨i,hi,hc⟩ := hm z
    exact ⟨i,hi.change (le_trans (by decide) u.wide) (u.rich _) (u.rich _),hc⟩
  have hl := (hv.tight p hn (congrArg state he) hw).2
  zify
  rw [← hl,← sum_add_distrib]
  have hs (z : ℕ) := ((u.active hw).2 z).rep.size (show 0 < h from le_trans (by decide) u.wide)
  simp only [Function.comp_apply,hs,sum_const,card_range,nsmul_eq_mul]

end FracDenom.OddPal
