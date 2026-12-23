/-
The largest price with an independent prefix dominates exactly the admissible lower bounds.
-/
import FracDenom.TransferRate

open Finset SimpleGraph
namespace FracDenom.Transfer

open Splice Swing Interpolation
variable {f h u v a b : ℕ → ℕ} {L B s t : ℕ} {E : Finset ℕ}
open Rings Mixed
variable {P d q r k c : ℕ}

def top (c L : ℕ) := roundUp (c*L+1) L

theorem top_ratio (hl : 0 < L) (hc : 2 ≤ c) : Base (top c L) (c*L+1) L :=
  CeilingTests.minimum (AllCeilings.upper_ratio hl hc)

theorem below (hf : Price f) (hl : 0 < L) :
    f ≤ top c L ↔ ∀ s, 0 < s → s ≤ L → f s ≤ c*s+1 := by
  refine ⟨fun h s hs he => (h s).trans_eq (AllCeilings.upper_initial hl c hs he),?_⟩
  exact AllCeilings.extend_cap hf hl

structure Model (f : ℕ → ℕ) (c L : ℕ) (u : ℕ → ℕ) : Prop where
  ordinary : u 1 = c+1
  independent : Universal u (Icc 1 L)
  range : Approx f (top c L) L u
  same : Same L (top c L) u

theorem Model.initial (m : Model f c L u) (hl : 0 < L) (hs : 0 < s) (he : s ≤ L) :
    u s = c*s+1 := (m.same.initial _ he).trans (AllCeilings.upper_initial hl c hs he)

theorem greatest (hf : Price f) (hp : 3 ≤ f 1) (hl : 0 < L) (hc : 2 ≤ c) (hb : 2 ≤ L → 3 ≤ c)
    (he : f ≤ top c L) : ∃ u, Model f c L u := by
  have ht := (top_ratio hl hc).price
  obtain ⟨u,hu,e⟩ := preserve hf hp ht he L
  refine ⟨u,?_,?_,hu,e⟩
  · have hw := AllCeilings.upper_initial hl c Nat.one_pos hl
    simpa using (e.initial _ hl).trans hw
  exact (e.tests hu.price ht hl (fun _ h => (mem_Icc.mp h).2)).mp
    (AllCeilings.upper_tests hl hc hb)

theorem feasible (hf : Price f) (hp : 3 ≤ f 1) (hl : 0 < L) :
    (∃ u, f ≤ u ∧ u 1 = c+1 ∧ Universal u (Icc 1 L)) ↔
    2 ≤ c ∧ (2 ≤ L → 3 ≤ c) ∧ ∀ s, 0 < s → s ≤ L → f s ≤ c*s+1 := by
  constructor
  · rintro ⟨u,hu,he,ht⟩
    have := hp.trans (hu 1)
    exact ⟨by omega,fun h => by have := AllCeilings.four ht h; omega,
      fun _ hs h => (hu _).trans (AllCeilings.cap ht he hs h)⟩
  rintro ⟨hc,hb,he⟩
  obtain ⟨u,m⟩ := greatest hf hp hl hc hb ((below hf hl).mpr he)
  exact ⟨u,m.range.low,m.ordinary,m.independent⟩

end FracDenom.Transfer
