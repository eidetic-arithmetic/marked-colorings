/-
Arbitrarily many independent loose folds at the exact ceiling.
The first selected fold can be prescribed.
-/
import FracDenom.CeilingNest

open Finset SimpleGraph
namespace FracDenom.CeilingTests
open Interpolation Swing Rings

variable {p k n t r h s : ℕ} {E : Finset ℕ}

structure Chain (r h p k n t : ℕ) (E : Finset ℕ) : Prop where
  pair : Stars.Pair p k n t
  length : 2*t < k
  lower : p*r < (2*r+1)*k
  upper : n*r ≤ (2*r+1)*t
  bound : k ≤ 4^h*r
  size : E.card = h
  start : r ∈ E
  range : ∀ s ∈ E, r ≤ s ∧ s ≤ t
  tests : ∀ s ∈ E, Price (bump (roundUp p k) s)

theorem begin_chain (hr : 0 < r) :
    Chain r 1 (4*r+4) (2*r+1) (2*r+1) r {r} := by
  refine ⟨first hr,by omega,by nlinarith,le_rfl,by rw [pow_one]; omega,
    card_singleton _,mem_singleton_self _,?_,?_⟩
  · simp
  intro s hs
  obtain rfl := mem_singleton.mp hs
  exact Windows.test (first hr) (by omega)

theorem Chain.step (c : Chain r h p k n t E) :
    Chain r (h+1) (3*p+2*n) (3*k+2*t) (n+p) (t+k) (insert (t+k) E) := by
  have d := advance c.pair
  have he := c.length
  have hl := c.lower
  have hu := c.upper
  have hh : t+k ∉ E := fun e => by have := (c.range _ e).2; omega
  refine ⟨d,by omega,by nlinarith only [hl,hu],by nlinarith only [hl,hu],?_,
    by rw [card_insert_of_notMem hh,c.size],mem_insert_of_mem c.start,?_,?_⟩
  · rw [pow_succ',mul_assoc]
    have := c.bound
    omega
  · intro s hs
    rcases mem_insert.mp hs with rfl|e
    · have := c.range _ c.start; omega
    have := c.range _ e
    omega
  intro s hs
  rcases mem_insert.mp hs with rfl|e
  · exact Windows.test d (by omega)
  have hs := c.range _ e
  exact promote (Price.circle d.large) (upward c.pair) (keep c.pair (by omega)) (c.tests _ e)

theorem chain (hr : 0 < r) (hh : 0 < h) : ∃ p k n t E, Chain r h p k n t E := by
  induction h,hh using Nat.le_induction with
  | base => exact ⟨_,_,_,_,_,begin_chain hr⟩
  | succ h _ ih =>
    obtain ⟨_,_,_,_,_,c⟩ := ih
    exact ⟨_,_,_,_,_,c.step⟩

end FracDenom.CeilingTests
