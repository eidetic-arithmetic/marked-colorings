/-
For P/D = (5r+3)/(2r+1) the two numerical conditions
permit all r odd folds below the denominator.
-/
import FracDenom.CeilingCount

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

theorem calculate {b j : ℕ} (hb : b < k) (e : p*t+b = k*j) :
    residual p k t = b := by
  have hk : 0 < k := by omega
  have hh : roundUp p k t ≤ j := (rounded hk).mpr (by omega)
  have hu : j ≤ roundUp p k t := by
    by_contra! h
    have hl := Nat.mul_le_mul_left k (show roundUp p k t+1 ≤ j from h)
    rw [Nat.mul_succ] at hl
    have := (rounded hk).mp (le_refl (roundUp p k t))
    omega
  unfold residual
  rw [hh.antisymm hu]
  omega

theorem odd_ratio (hr : 0 < r) : Ratio (5*r+3) (2*r+1) := by
  refine ⟨by omega,by omega,?_⟩
  exact Farey.coprime (show (5*r+3)*2 = 5*(2*r+1)+1 by omega)

theorem odd_error (hj : s < r) : residual (5*r+3) (2*r+1) (2*s+1) = r-s := by
  apply calculate (j := 5*s+3) (by omega)
  have h : (5*r+3)*(2*s+1)+r = (2*r+1)*(5*s+3)+s := by ring
  omega

theorem even_error (hs : 0 < s) (hj : s ≤ r) :
    residual (5*r+3) (2*r+1) (2*s) = 2*r+1-s := by
  apply calculate (j := 5*s+1) (by omega)
  have h : (5*r+3)*(2*s)+(2*r+1) = (2*r+1)*(5*s+1)+s := by ring
  omega

theorem odd_candidate (hs : s < r) : Candidate (5*r+3) (2*r+1) (2*s+1) := by
  rw [characterize (by omega),odd_error hs]
  refine ⟨by omega,fun i hi he => ?_⟩
  rcases Nat.even_or_odd i with ⟨j,rfl⟩|⟨j,rfl⟩
  · rw [show j+j=2*j by omega,even_error (by omega) (by omega)]
    omega
  rw [odd_error (by omega)]
  omega

theorem many (r : ℕ) :
    ∃ E : Finset ℕ, E.card = r ∧ (∀ t ∈ E, Candidate (5*r+3) (2*r+1) t) ∧
      (∀ t ∈ E, ¬(2*r+1) ∣ t) ∧ ∀ t, t ∈ E ↔ Odd t ∧ t < 2*r+1 := by
  let E := (Finset.range r).image fun i => 2*i+1
  have he (t) : t ∈ E ↔ Odd t ∧ t < 2*r+1 := by
    refine ⟨fun h => ?_,?_⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      rw [mem_range] at hi
      exact ⟨⟨i,rfl⟩,by omega⟩
    rintro ⟨⟨i,rfl⟩,hi⟩
    exact mem_image.mpr ⟨i,mem_range.mpr (by omega),rfl⟩
  refine ⟨E,?_,?_,?_,he⟩
  · exact (card_image_of_injective _ (show Function.Injective (fun i : ℕ => 2*i+1)
      from fun _ _ e => by dsimp at e; omega)).trans (card_range _)
  · intro t ht
    obtain ⟨⟨i,rfl⟩,hi⟩ := (he _).mp ht
    exact odd_candidate (by omega)
  intro t ht h
  obtain ⟨⟨i,rfl⟩,hi⟩ := (he _).mp ht
  exact hi.not_ge (Nat.le_of_dvd (by omega) h)

end FracDenom.CeilingTests
