/-
The numerical eligibility predicate exactly matches the independent marked tests below the first tight fold.
-/
import FracDenom.StepCountBase

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Slope.error (v : Slope d a) (t : ℕ) :
    CeilingTests.residual (2*d+a) d t = err d a t := by
  obtain ⟨k,hk⟩ := hit v.den a t
  exact CeilingTests.calculate (j := 2*t+k) (err_lt v.den a t) (by
    rw [add_mul,add_assoc,hk]; ring)

theorem Good.iff_eligible (v : Slope d a) : Good d a t ↔ Orbit.Eligible (2*d+a) d t := by
  simp only [Orbit.Eligible,v.error]
  constructor
  · intro h
    exact ⟨h.pos,h.le,by have := h.low; omega,h.record⟩
  rintro ⟨ht,hl,hb,hc⟩
  exact ⟨ht,hl,by omega,hc⟩

theorem loose_iff (v : Slope d a) :
    Loose d a E ↔ Interpolation.Universal (roundUp (2*d+a) d) E ∧ ∀ t ∈ E, ¬ d ∣ t := by
  rw [Orbit.classify v.ratio v.top]
  refine ⟨fun h => ⟨fun t ht => (Good.iff_eligible v).mp (h t ht).1,
    fun t ht hu => (h t ht).2.not_ge (Nat.le_of_dvd (h t ht).1.pos hu)⟩,?_⟩
  rintro ⟨he,hl⟩ t ht
  have hh := (Good.iff_eligible v).mpr (he t ht)
  exact ⟨hh,hh.le.lt_of_ne (fun h => hl _ ht (by rw [h]))⟩

theorem Slope.last (v : Slope d a) : Good d a d :=
  (Good.iff_eligible v).mpr (Orbit.last_eligible v.ratio)

theorem err_last (a d : ℕ) : err d a d = 0 := by simp [err]

theorem Slope.early (v : Slope d a) (ht : 0 < t) (hl : t < d) : 0 < err d a t := by
  have := v.last.record _ ht hl
  rwa [err_last] at this

theorem Slope.distinct (v : Slope d a) (hu : 0 < s) (ht : t ≤ d) (he : s ≤ t)
    (h : err d a s = err d a t) : s = t := by
  obtain ⟨i,hi⟩ := hit v.den a s
  obtain ⟨j,hj⟩ := hit v.den a t
  have hh : d ∣ t-s := v.red.symm.dvd_of_dvd_mul_left (by
    refine ⟨j-i,?_⟩
    rw [Nat.mul_sub,Nat.mul_sub]
    omega)
  by_contra! hn
  have := Nat.le_of_dvd (by omega : 0 < t-s) hh
  omega

end FracDenom.StepCount
