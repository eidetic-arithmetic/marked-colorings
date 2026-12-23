/-
Extra early records in the progressions of differences five and seven.
-/
import FracDenom.StepCountAttain

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Slope.one (v : Slope d a) (he : d < 2*a) : Good d a 1 ∧ 1 < d := by
  have := v.pos
  have := v.lt
  exact ⟨⟨Nat.one_pos,by omega,by rw [v.first_value]; omega,by intros; omega⟩,by omega⟩

theorem Slope.three (v : Slope d a) (he : a*7 = 4*d+1) :
    Good d a 3 ∧ 3 < d := by
  have hh : err d a 3 = 2*d-3*a := err_eq (by omega) (k := 2) (by omega)
  have hv : err d a 2 = 2*d-2*a := err_eq (by omega) (k := 2) (by omega)
  refine ⟨⟨by decide,by omega,by omega,fun i hi hl => ?_⟩,by omega⟩
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl
  · rw [v.first_value]; omega
  omega

theorem first_bonus (h : Run d a r 1 c u m 0) (v : Slope d a) (hu : 1 < u)
    (he : d < 2*a) : Attain d a (m+1) := by
  have hb : Loose d a {1} := by simpa [Loose] using v.one he
  simpa using h.extras hb (fun t ht => Or.inl (by rwa [mem_singleton.mp ht]))

theorem double_bonus (h : Run d a 7 1 4 5 m 0) (v : Slope d a) :
    Attain d a (m+2) := by
  have he := h.eq
  have hb : Loose d a {1,3} := by
    intro t ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact v.one (by omega)
    exact v.three he
  have hw := h.extras hb (fun t ht => Or.inl (by simp at ht; omega))
  simpa [show ({1,3} : Finset ℕ).card = 2 by decide] using hw

end FracDenom.StepCount
