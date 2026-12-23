/-
A fixed chain of tests realizes every sum of the generators.
The running list may increase either one of its two counts.
-/
import FracDenom.WideStep

open Finset
namespace FracDenom.Wide
open Balance Excess Halves Petal Exchange

def work (T : Finset (ℕ × ℕ)) := ∑ u ∈ T, (4237+804*Nat.clog 2 u.1)

theorem chain (T : Finset (ℕ × ℕ))
    (v : Valid (AddSubmonoid.closure (T : Set (ℕ × ℕ)))) :
    Sketch (run (AddSubmonoid.closure (T : Set (ℕ × ℕ)))) (4+work T) := by
  induction T using Finset.induction_on with
  | empty => simpa [work] using Wide.empty
  | @insert i T h ih =>
    obtain ⟨p,a⟩ := i
    have l : a ≤ 3*p := v (p,a) (AddSubmonoid.subset_closure (mem_insert_self ..))
    have c : work (insert (p,a) T) = 4237+804*Nat.clog 2 p + work T := sum_insert h
    rw [coe_insert,← Set.singleton_union,AddSubmonoid.closure_union,sup_comm] at v ⊢
    have d : Valid (AddSubmonoid.closure (T : Set (ℕ × ℕ))) :=
      fun x hx => v x (AddSubmonoid.mem_sup.mpr ⟨x,hx,0,AddSubmonoid.zero_mem _,add_zero x⟩)
    rw [c]
    by_cases hp : 0 < p
    · exact Scheme.grow (by omega) (advance (ih d) d hp l (Nat.le_pow_clog (by decide) _))
    have e : ((p,a) : ℕ × ℕ) = 0 := Prod.ext (show p = 0 by omega) (show a = 0 by omega)
    have z : AddSubmonoid.closure {(p,a)} = ⊥ := by
      apply le_bot_iff.mp
      rw [AddSubmonoid.closure_le,Set.singleton_subset_iff,e]
      exact AddSubmonoid.zero_mem _
    rw [z,sup_bot_eq]
    exact Scheme.grow (by omega) (ih d)

end FracDenom.Wide
