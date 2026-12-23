/-
Independent finite tables directly on a rounded fractional
bound. The first tight fold is available as one further test.
-/
import FracDenom.CeilingChain
import FracDenom.MixedAtom
import FracDenom.LowCriterion
import FracDenom.CircleMonoid

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

theorem minimum (a : Ratio p k) : Mixed.Base (roundUp p k) p k := by
  have h : roundUp p k k = p := by simpa using rounded_mul a.den p 1
  exact ⟨a,Price.circle a,fun _ => (rounded a.den).mp le_rfl,k,a.den,
    by rw [h,mul_comm]⟩

theorem three (a : Ratio p k) : 3 ≤ roundUp p k 1 := by
  by_contra! h
  have := (rounded a.den).mp (show roundUp p k 1 ≤ 2 by omega)
  rw [mul_one] at this
  have := a.room
  omega

theorem independent (a : Ratio p k) (w : ∀ s ∈ E, Price (bump (roundUp p k) s)) :
    Universal (roundUp p k) (insert k E) := by
  apply (Low.criterion ..).mpr
  refine ⟨three a,Price.circle a,fun s hs => ?_⟩
  rcases mem_insert.mp hs with rfl|e
  · exact Five.transfer a
  exact w _ e

structure Exact (r h p k : ℕ) (E : Finset ℕ) : Prop where
  ratio : Ratio p k
  close : p*r < (2*r+1)*k
  bound : k ≤ 4^h*r
  size : E.card = h
  start : r ∈ E
  range : ∀ s ∈ E, r ≤ s ∧ s < k
  tests : Universal (roundUp p k) E
  extra : Universal (roundUp p k) (insert k E)

theorem exact_ceiling (hr : 0 < r) (hh : 0 < h) : ∃ p k E, Exact r h p k E := by
  obtain ⟨p,k,n,t,E,c⟩ := chain hr hh
  have a := c.pair.large
  exact ⟨p,k,E,a,c.lower,c.bound,c.size,c.start,
    fun s hs => by have := c.range _ hs; have := c.length; omega,
    (Low.criterion ..).mpr ⟨three a,Price.circle a,c.tests⟩,independent a c.tests⟩

theorem Exact.matching {I J : Type} [Fintype I] [Fintype J] (c : Exact r h p k E)
    (R : Policy (roundUp p k) I J) :
    Realizes (roundUp p k) E R ↔ Coherent E R := c.tests _ _ R

end FracDenom.CeilingTests
