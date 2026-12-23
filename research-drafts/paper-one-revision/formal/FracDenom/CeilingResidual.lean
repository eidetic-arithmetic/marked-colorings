/-
Strict subadditivity is a record low of the rounding error.
Two-name descent places a second bound on that error.
-/
import FracDenom.CeilingTests
import FracDenom.DescentPrices

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

def residual (p k s : ℕ) := k*roundUp p k s - p*s

def Candidate (p k t : ℕ) :=
  roundUp p k t + 3 ≤ roundUp p k (t+1) ∧
    ∀ i j, 0 < i → 0 < j → i+j = t →
      roundUp p k t < roundUp p k i + roundUp p k j

theorem necessary (d : Ratio p k) (u : Universal (roundUp p k) E) (ht : t ∈ E) :
    Candidate p k t := Descent.strict ⟨(minimum d).scale,u.bump_price ht⟩

theorem remainder (hk : 0 < k) (p s : ℕ) :
    p*s + residual p k s = k*roundUp p k s :=
  Nat.add_sub_of_le ((rounded hk).mp le_rfl)

theorem positive (d : Ratio p k) (ht : 0 < t) (hl : t < k) :
    0 < residual p k t := by
  have he := remainder d.den p t
  by_contra! hu
  have hv : k ∣ p*t := ⟨roundUp p k t,by omega⟩
  exact hl.not_ge (Nat.le_of_dvd ht (d.reduced.symm.dvd_of_dvd_mul_left hv))

theorem next_iff (hk : 0 < k) :
    roundUp p k t + 3 ≤ roundUp p k (t+1) ↔ residual p k t + 2*k < p := by
  rw [show roundUp p k t + 3 = (roundUp p k t+2)+1 by omega,
    Nat.add_one_le_iff,← not_le,rounded hk,mul_add k,Nat.mul_succ p]
  have := remainder hk p t
  omega

theorem split_iff (hk : 0 < k) {i j : ℕ} (e : i+j = t) :
    roundUp p k t < roundUp p k i + roundUp p k j ↔ residual p k t < residual p k i := by
  have hu := (rounded hk).mp (le_refl (roundUp p k i))
  have ht := (rounded hk).mp (le_refl (roundUp p k t))
  have hj := (rounded hk).mp (le_refl (roundUp p k j))
  have hl := Farey.ceiling hk p j
  subst t
  rw [← Nat.mul_lt_mul_left hk,mul_add,residual,residual,mul_add p]
  rw [mul_add p] at ht
  constructor
  · intro h
    have hh := Nat.mul_le_mul_left k (show roundUp p k (i+j)+1 ≤ roundUp p k i + roundUp p k j by
      exact Nat.lt_of_mul_lt_mul_left (by rw [mul_add]; exact h))
    rw [Nat.mul_succ k,mul_add k] at hh
    omega
  omega

end FracDenom.CeilingTests
