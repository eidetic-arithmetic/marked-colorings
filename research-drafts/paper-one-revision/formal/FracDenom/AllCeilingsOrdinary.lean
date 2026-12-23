/-
The ordinary comparison price confines an independent interval between two arithmetic progressions.
-/
import FracDenom.AllCeilingsCriterion

open Finset SimpleGraph
namespace FracDenom.AllCeilings

open Rings Swing Interpolation CeilingTests
variable {P d c r n t s h q k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}

theorem rises (u : Universal f (Icc 1 L)) (ht : t ∈ Icc 1 L) :
    f t+3 ≤ f (t+1) := by
  obtain ⟨_,h⟩ := IntegerLine.input u ht
  exact (Descent.strict h).1

theorem four (u : Universal f (Icc 1 L)) (hl : 2 ≤ L) : 4 ≤ f 1 := by
  have hi := rises u (mem_Icc.mpr ⟨show 1 ≤ 1 from le_rfl,by omega⟩)
  change f 1+3 ≤ f 2 at hi
  have hr := u.strict (mem_Icc.mpr ⟨show 1 ≤ 2 by decide,hl⟩) Nat.one_pos Nat.one_pos rfl
  omega

theorem floor (u : Universal f (Icc 1 L)) (ht : 0 < t) (hl : t ≤ L+1) :
    f 1 + 3*(t-1) ≤ f t := by
  induction t,ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have := rises u (mem_Icc.mpr ⟨ht,by omega⟩)
    have := ih (by omega)
    omega

theorem cap (u : Universal f (Icc 1 L)) (hk : f 1 = c+1) (ht : 0 < t) (hl : t ≤ L) :
    f t ≤ c*t+1 := by
  induction t,ht using Nat.le_induction with
  | base => simp [hk]
  | succ t ht ih =>
    have := u.strict (mem_Icc.mpr ⟨by omega,hl⟩) ht Nat.one_pos rfl
    have := ih (by omega)
    rw [Nat.mul_succ]
    omega

theorem forced (u : Universal f (Icc 1 L)) (hk : f 1 = 4) (ht : 0 < t) (hl : t ≤ L) :
    f t = 3*t+1 := by
  have := cap u (c := 3) hk ht hl
  have := floor u ht (Nat.le_succ_of_le hl)
  omega

theorem rate (u : Universal f (Icc 1 L)) (hk : f 1 = c+1) (hl : 0 < L)
    (hr : ∀ s, P*s ≤ d*f s) : P*L ≤ d*(c*L+1) :=
  (hr _).trans (Nat.mul_le_mul_left _ (cap u hk hl le_rfl))

end FracDenom.AllCeilings
