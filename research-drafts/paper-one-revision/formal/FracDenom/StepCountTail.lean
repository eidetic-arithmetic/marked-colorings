/-
At denominators congruent to two modulo eight the two smallest positive errors follow the progression in order.
-/
import FracDenom.StepCountHalf

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Slope.last_two (v : Slope d a) (ht : 0 < t) (hl : t < s) (hs : s < d)
    (he : err d a t = 2) (hh : err d a s = 1) (ha : 2 < a) :
    Loose d a {t,s} := by
  intro i hi
  simp only [mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl
  · refine ⟨⟨ht,by omega,by omega,fun i hi hu => ?_⟩,by omega⟩
    have hp := v.early hi (hu.trans (hl.trans hs))
    have h1 : err d a i ≠ 1 := fun hv =>
      (hu.trans hl).ne (v.distinct hi hs.le (hu.trans hl).le (hv.trans hh.symm))
    have h2 : err d a i ≠ 2 := fun hv =>
      hu.ne (v.distinct hi (hl.trans hs).le hu.le (hv.trans he.symm))
    omega
  refine ⟨⟨by omega,hs.le,by omega,fun i hi hu => ?_⟩,hs⟩
  have hp := v.early hi (hu.trans hs)
  have h1 : err d a i ≠ 1 := fun hv =>
    hu.ne (v.distinct hi hs.le hu.le (hv.trans hh.symm))
  omega

theorem eighth_two (m : ℕ) : Achievable (8*m+10) (target (8*m+10) 8) := by
  have v : Slope (8*m+10) (4*m+7) := half_slope (by omega) (by omega) (by omega)
  have h : Run (8*m+10) (4*m+7) 2 4 1 1 m 3 :=
    ⟨⟨by decide,by decide,by decide,by decide,by omega⟩,by omega,by decide,
      by decide,by decide,by decide,by omega⟩
  have ht : err (8*m+10) (4*m+7) (4*m+4) = 2 :=
    err_eq (k := 2*m+3) (by omega) (by ring)
  have hs : err (8*m+10) (4*m+7) (6*m+7) = 1 :=
    err_eq (k := 3*m+5) (by omega) (by ring)
  have he := v.last_two (by omega) (by omega) (by omega) ht hs (by omega)
  have hf := h.extras he (fun t hv => by
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl|rfl <;> omega)
  have hc : ({4*m+4,6*m+7} : Finset ℕ).card = 2 := card_pair (by omega)
  rw [hc,ite_eq_right (by decide : ¬ 3 = 0)] at hf
  refine ⟨_,v,?_⟩
  rw [show target (8*m+10) 8 = m+1+2 by unfold target bonus; split_ifs <;> omega]
  exact hf

end FracDenom.StepCount
