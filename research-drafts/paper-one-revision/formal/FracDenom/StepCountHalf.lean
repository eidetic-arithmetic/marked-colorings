/-
For the remaining two divisors the numerator can be one or two above half the denominator.
-/
import FracDenom.StepCountAttain

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem half_slope (ha : a < d) (ho : a%2 = 1) (he : 2*a = d+2 ∨ 2*a = d+4) :
    Slope d a := by
  refine ⟨by omega,ha,Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
  let g := Nat.gcd a d
  have hg : g ∣ 2*a := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) _
  have hd : g ∣ d := Nat.gcd_dvd_right ..
  have hf : g ∣ 4 := by
    rcases he with he|he
    · rw [he] at hg
      exact dvd_trans ((Nat.dvd_add_right hd).mp hg) (by decide)
    rwa [he,Nat.dvd_add_right hd] at hg
  have ha' : g ∣ a := Nat.gcd_dvd_left ..
  have hl := Nat.le_of_dvd (by decide : 0 < 4) hf
  have hp : 0 < g := Nat.gcd_pos_of_pos_right _ (by omega)
  change g = 1
  interval_cases g <;> omega

theorem quarter (hm : 0 < m) : Achievable (4*m+4) (target (4*m+4) 4) := by
  have v : Slope (4*m+4) (2*m+3) := half_slope (by omega) (by omega) (by omega)
  have h : Run (4*m+4) (2*m+3) 2 2 1 1 m 1 :=
    ⟨⟨by decide,by decide,by decide,by decide,by omega⟩,by omega,by decide,
      by decide,by decide,by decide,by omega⟩
  refine ⟨_,v,?_⟩
  rw [show target (4*m+4) 4 = m+1 by norm_num [target,bonus]]
  exact h.alone

theorem eighth_six (hm : 0 < m) : Achievable (8*m+6) (target (8*m+6) 8) := by
  have v : Slope (8*m+6) (4*m+5) := half_slope (by omega) (by omega) (by omega)
  have h : Run (8*m+6) (4*m+5) 2 4 1 1 m 1 :=
    ⟨⟨by decide,by decide,by decide,by decide,by omega⟩,by omega,by decide,
      by decide,by decide,by decide,by omega⟩
  refine ⟨_,v,?_⟩
  rw [show target (8*m+6) 8 = m+1 by norm_num [target,bonus]; omega]
  exact h.alone

end FracDenom.StepCount
