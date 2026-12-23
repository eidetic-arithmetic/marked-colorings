/-
At a record low rounding error every earlier rounded slope is strictly larger.
-/
import FracDenom.OrbitSurcharges

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}
open CeilingTests
variable {P d i j : ℕ}


theorem low_slope (u : Ratio P d) (v : Candidate P d t) (hi : 0 < i) (he : i < t) :
    roundUp P d t * i < roundUp P d i * t := by
  have hh := ((characterize u.den).mp v).2 i hi he
  have hu := CeilingTests.remainder u.den P t
  have hv := CeilingTests.remainder u.den P i
  have hn := (Nat.mul_lt_mul_of_pos_right hh hi).trans_le (Nat.mul_le_mul_left _ he.le)
  apply lt_of_mul_lt_mul_left _ u.den.le
  rw [← mul_assoc,← mul_assoc,← hu,← hv,add_mul,add_mul,mul_assoc,mul_assoc P,mul_comm t i]
  omega

theorem low_coprime (u : Ratio P d) (v : Candidate P d t) (ht : 0 < t) :
    Nat.Coprime (roundUp P d t) t := by
  let n := roundUp P d t
  let g := Nat.gcd n t
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ ht
  apply Nat.coprime_iff_gcd_eq_one.mpr
  change g = 1
  by_contra hv
  obtain ⟨a,ha⟩ : g ∣ t := Nat.gcd_dvd_right ..
  obtain ⟨b,hb⟩ : g ∣ n := Nat.gcd_dvd_left ..
  have hi : 0 < a := Nat.pos_of_ne_zero (fun e => by rw [e,mul_zero] at ha; omega)
  have hl : a < t := by
    rw [ha,← one_mul a]
    have he : 1 < g := by omega
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right he hi
  have he := low_slope u v hi hl
  have hp : P*t ≤ d*n := (rounded u.den).mp le_rfl
  rw [ha,hb,mul_left_comm P,mul_left_comm d] at hp
  have hm := (rounded u.den).mpr (Nat.le_of_mul_le_mul_left hp hg)
  change n*a < _ at he
  apply he.not_ge
  refine (Nat.mul_le_mul_right _ hm).trans_eq ?_
  rw [ha,hb]
  ring

theorem low_approx (u : Ratio P d) (v : Candidate P d t) (hi : 0 < i) (he : i < t)
    (hw : i*roundUp P d t = j*t+1) : j*d < i*P := by
  have h := low_slope u v hi he
  rw [mul_comm _ i,hw] at h
  have hv : ¬roundUp P d i ≤ j := fun e => by
    have := Nat.mul_le_mul_right t e
    omega
  rw [mul_comm j,mul_comm i]
  exact lt_of_not_ge (mt (rounded u.den).mpr hv)

end FracDenom.Orbit
