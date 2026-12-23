/-
The exact maximum over reduced prices with a fixed denominator, with the tight test freely adjoined.
-/
import FracDenom.StepCountTail
import FracDenom.StepCountPrimes

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem prime_row (hd : r < d) (hr : r = 2 ∨ r = 3 ∨ r = 5 ∨ r = 7)
    (he : d%r ≠ 0) : Achievable d (target d r) := by
  have hp : Nat.Prime r := by rcases hr with rfl|rfl|rfl|rfl <;> decide
  exact prime_lower hr hd (hp.coprime_iff_not_dvd.mpr (mt Nat.mod_eq_zero_of_dvd he)).symm

theorem lower (hd : 1 < d) : Achievable d (maximum d) := by
  by_cases he : d = 2
  · subst d
    exact ⟨1,⟨by decide,by decide,by decide⟩,∅,by simp [Loose],by decide⟩
  unfold maximum
  rcases levels d with ⟨h,ht⟩|⟨h,ht,hu⟩|⟨h,hv,ht⟩|⟨h,hv,ht⟩|⟨h,hv,ht,-⟩|⟨h,hv⟩ <;> rw [h]
  · exact prime_row (by omega) (by simp) ht
  · exact prime_row (by omega) (by simp) hu
  · obtain ⟨m,hm,hm'⟩ : ∃ m > 0, d = 4*m+4 := ⟨d/4-1,by omega,by omega⟩
    rw [hm']
    exact quarter hm
  · exact prime_row (by omega) (by simp) ht
  · exact prime_row (by omega) (by simp) ht
  have hu : d%4 = 2 ∧ 90 ≤ d := by omega
  rcases (show d%8 = 2 ∨ d%8 = 6 by omega) with hh|hh
  · rw [show d = 8*(d/8-1)+10 by omega]
    exact eighth_two _
  rw [show d = 8*(d/8)+6 by omega]
  exact eighth_six (by omega)

theorem sharp (hd : 1 < d) :
    ∃ (P : ℕ) (E : Finset ℕ), Ratio P d ∧ P < 3*d ∧ E.card = maximum d ∧
      (∀ t ∈ E, ¬ d ∣ t) ∧ Interpolation.Universal (roundUp P d) E ∧
      Interpolation.Universal (roundUp P d) (insert d E) := by
  obtain ⟨a,v,E,h,hc⟩ := lower hd
  obtain ⟨he,hu⟩ := (loose_iff v).mp h
  refine ⟨_,E,v.ratio,v.top,hc,hu,he,(Orbit.classify v.ratio v.top).mpr ?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|h
  · exact Orbit.last_eligible v.ratio
  exact (Orbit.classify v.ratio v.top).mp he t h

theorem all_counts (hd : 1 < d) :
    (∃ (P : ℕ) (E : Finset ℕ), Ratio P d ∧ P < 3*d ∧ E.card = n ∧
      (∀ t ∈ E, ¬ d ∣ t) ∧ Interpolation.Universal (roundUp P d) E) ↔ n ≤ maximum d := by
  constructor
  · rintro ⟨P,E,hp,hu,rfl,hl,he⟩
    exact upper_tests hp hu he hl
  intro hn
  obtain ⟨a,v,E,h,hc⟩ := lower hd
  obtain ⟨F,hf,hs⟩ := exists_subset_card_eq (hn.trans_eq hc.symm)
  obtain ⟨he,hu⟩ := (loose_iff (E := F) v).mp (fun t ht => h t (hf ht))
  exact ⟨_,F,v.ratio,v.top,hs,hu,he⟩

end FracDenom.StepCount
