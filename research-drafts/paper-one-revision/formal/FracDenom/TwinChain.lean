/-
Each generator only needs to be installed once. A zero generator
can be omitted, including for the empty target.
-/
import FracDenom.TwinStep

open Finset
namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

def work (T : Finset (ℕ × ℕ)) := ∑ i ∈ T, (235+804*Nat.clog 2 (i.1+i.2))

theorem chain (T : Finset (ℕ × ℕ)) :
    Sketch (run (AddSubmonoid.closure (T : Set (ℕ × ℕ)))) (4+work T) := by
  induction T using Finset.induction_on with
  | empty => simpa [work] using run_empty
  | @insert i T h ih =>
    obtain ⟨a,b⟩ := i
    have c : work (insert (a,b) T) = 235+804*Nat.clog 2 (a+b) + work T := sum_insert h
    rw [coe_insert,← Set.singleton_union,AddSubmonoid.closure_union,sup_comm,c]
    by_cases hp : 0 < a+b
    · exact Scheme.grow (by omega) (run_step ih hp (Nat.le_pow_clog (by decide) _))
    have e : ((a,b) : ℕ × ℕ) = 0 := Prod.ext (show a = 0 by omega) (show b = 0 by omega)
    have z : AddSubmonoid.closure {(a,b)} = ⊥ := by
      apply le_bot_iff.mp
      rw [AddSubmonoid.closure_le,Set.singleton_subset_iff,e]
      exact AddSubmonoid.zero_mem _
    rw [z,sup_bot_eq]
    exact Scheme.grow (by omega) ih

end FracDenom.Twin
