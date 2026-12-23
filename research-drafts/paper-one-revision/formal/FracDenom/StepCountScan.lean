/-
A single pass over the positive folds counts every strict new low below the initial error bound.
-/
import FracDenom.StepCountTable

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


def scan (d a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (a,0)
  | n+1 => match scan d a n with
    | (b,k) => if err d a (n+1) < b then (err d a (n+1),k+1) else (b,k)

theorem scan_step (d a n : ℕ) :
    scan d a (n+1) =
      if err d a (n+1) < (scan d a n).1 then (err d a (n+1),(scan d a n).2+1)
      else scan d a n := by
  rw [scan]

theorem scan_lower (h : Good d a t) (hn : n < t) : err d a t < (scan d a n).1 := by
  induction n with
  | zero => exact h.low
  | succ n ih =>
    rw [scan_step]
    split
    · exact h.record _ (Nat.succ_pos _) hn
    exact ih (by omega)

theorem scan_upper (w : Loose d a E) (he : ∀ i ∈ E, i ≤ n) : E.card ≤ (scan d a n).2 := by
  induction n generalizing E with
  | zero =>
    have hh : E = ∅ := eq_empty_iff_forall_notMem.mpr
      (fun i hi => (w i hi).1.pos.not_ge (he i hi))
    simp [hh]
  | succ n ih =>
    have hf : (E.erase (n+1)).card ≤ (scan d a n).2 := by
      apply ih (fun _ h => w _ (mem_erase.mp h).2)
      intro i h
      obtain ⟨hne,hi⟩ := mem_erase.mp h
      have := he i hi
      omega
    rw [scan_step]
    by_cases hl : n+1 ∈ E
    · rw [ite_eq_left (scan_lower (w _ hl).1 (Nat.lt_succ_self _)),← card_erase_add_one hl]
      exact Nat.succ_le_succ hf
    rw [erase_eq_of_notMem hl] at hf
    split
    · exact hf.trans (Nat.le_succ _)
    exact hf

theorem by_scan (w : Loose d a E) : E.card ≤ (scan d a (d-1)).2 :=
  scan_upper w (fun i hi => by have := (w i hi).2; omega)

end FracDenom.StepCount
