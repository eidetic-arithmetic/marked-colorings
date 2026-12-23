/-
Choosing a strict rational threshold separately at each candidate fold.
-/
import FracDenom.OrbitLowPoint

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}
open CeilingTests
variable {P d i j : ℕ}


theorem inverse_large (hh : 0 < h) (hl : 2*t+2 ≤ n) (hu : n ≤ 3*t)
    (he : h*n = q*t+1) : 2*h < q ∧ 2 ≤ h := by
  have hv := Nat.mul_le_mul_left h hl
  rw [he,mul_add,← mul_assoc,mul_comm h 2] at hv
  have hp : 2*h < q := by
    by_contra! hm
    have := Nat.mul_le_mul_right t hm
    omega
  refine ⟨hp,?_⟩
  by_contra! hn
  have hx : h = 1 := by omega
  rw [hx,one_mul] at he
  have := Nat.mul_le_mul_right t (show 3 ≤ q by omega)
  omega

theorem choose_line (u : Ratio P d) (up : P < 3*d) (v : Candidate P d t) (ht : 0 < t) :
    ∃ q h, 2*h < q ∧ 2 ≤ h ∧ q*d < h*P ∧ h*roundUp P d t = q*t+1 := by
  have hl : 2*t < roundUp P d t := by
    rw [← not_le,rounded u.den,← mul_assoc,mul_comm d]
    exact (Nat.mul_lt_mul_of_pos_right u.room ht).not_ge
  by_cases he : roundUp P d t = 2*t+1
  · refine ⟨2*(t+1)+1,t+1,by omega,by omega,?_,by rw [he]; ring⟩
    have hp := v.1
    have hv : ¬roundUp P d (t+1) ≤ 2*(t+1)+1 := by omega
    rw [rounded u.den,not_le] at hv
    rwa [mul_comm _ d,mul_comm _ P]
  have hu : roundUp P d t ≤ 3*t := (rounded u.den).mpr (by
    rw [← mul_assoc,mul_comm d]
    exact Nat.mul_le_mul_right t up.le)
  obtain ⟨h,q,hh,hv,hw⟩ := Farey.invert (show 1 < t by omega) (low_coprime u v ht)
  obtain ⟨hq,hb⟩ := inverse_large hh (by omega) hu hw
  exact ⟨q,h,hq,hb,low_approx u v hh hv hw,hw⟩

theorem raise_candidate (u : Ratio P d) (up : P < 3*d) (v : Candidate P d t) (ht : 0 < t) :
    Price (bump (roundUp P d) t) := by
  obtain ⟨q,h,hq,hh,hv,he⟩ := choose_line u up v ht
  exact enabled_test hq hh (Price.circle u) (fun _ => above u hv) he

end FracDenom.Orbit
