/-
An exact linear scan, the two lines at denominator ninety, and the worst asymptotic progression.
-/
import FracDenom.StepCountSharp

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem scan_min (d a n : ℕ) : (scan d a n).1 ≤ a ∧
    ∀ s, 0 < s → s ≤ n → (scan d a n).1 ≤ err d a s := by
  induction n with
  | zero => exact ⟨le_rfl,fun s hs he => (hs.not_ge he).elim⟩
  | succ n ih =>
    rw [scan_step]
    split <;> refine ⟨by have := ih.1; omega,?_⟩ <;> intro s hs he
    all_goals
      rcases he.eq_or_lt with rfl|hl
      · omega
      have := ih.2 s hs (Nat.le_of_lt_succ hl)
      omega

theorem record_step (hn : n+1 ≤ d) :
    Good d a (n+1) ↔ err d a (n+1) < (scan d a n).1 :=
  ⟨fun h => scan_lower h (Nat.lt_succ_self _), fun h =>
    ⟨Nat.succ_pos _,hn,h.trans_le (scan_min ..).1,fun s hs ht =>
      h.trans_le ((scan_min ..).2 s hs (Nat.le_of_lt_succ ht))⟩⟩

def records (d a : ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => if err d a (n+1) < (scan d a n).1 then (n+1) :: records d a n else records d a n

theorem mem_records (hn : n ≤ d) : t ∈ records d a n ↔ Good d a t ∧ t ≤ n := by
  induction n with
  | zero =>
    simp only [records,List.not_mem_nil,false_iff]
    exact fun h => h.1.pos.not_ge h.2
  | succ n ih =>
    rw [records]
    specialize ih (by omega)
    split
    · rename_i hg
      have hg' := (record_step hn).mpr hg
      rw [List.mem_cons,ih]
      exact ⟨by rintro (rfl|⟨h,hl⟩) <;> exact ⟨by assumption,by omega⟩,
        fun ⟨h,hl⟩ => hl.eq_or_lt.imp id (fun he => ⟨h,Nat.le_of_lt_succ he⟩)⟩
    rename_i hg
    have hg' := mt (record_step hn).mp hg
    rw [ih]
    exact ⟨fun h => ⟨h.1,by omega⟩, fun ⟨h,hl⟩ => ⟨h,by
      rcases hl.eq_or_lt with rfl|he
      · contradiction
      omega⟩⟩

theorem records_length (d a n : ℕ) : (records d a n).length = (scan d a n).2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [records,scan_step]; split <;> simp [ih]

theorem read_iff (v : Slope d a) :
    Interpolation.Universal (roundUp (2*d+a) d) E ↔
      ∀ t ∈ E, t ∈ records d a d := by
  simp only [Orbit.classify v.ratio v.top,mem_records (le_refl d),← Good.iff_eligible v,
    and_iff_left_of_imp (fun h : Good d a _ => h.le)]

theorem attained_checks :
    (scan 6 5 5).2 = 1 ∧ (scan 30 11 29).2 = 4 ∧ (scan 90 47 89).2 = 13 := by
  decide +kernel

set_option maxHeartbeats 800000 in
theorem ninety_picture :
    records 90 47 90 = [90,67,44,21,19,17,15,13,11,9,7,5,3,1] ∧
    (∀ i : Fin 11, err 90 47 (1+2*i.val) = 43-4*i.val) ∧
    err 90 47 44 = 2 ∧ err 90 47 67 = 1 ∧ err 90 47 90 = 0 := by
  decide +kernel

theorem eighth_sharp (k : ℕ) :
    let d := 420*k+210
    d/8+1 ≤ maximum d ∧ maximum d ≤ d/8+2 := by
  have he : level (420*k+210) = 8 := by
    unfold level
    split_ifs <;> omega
  dsimp only [maximum]
  rw [he]
  unfold target bonus
  split_ifs <;> omega

end FracDenom.StepCount
