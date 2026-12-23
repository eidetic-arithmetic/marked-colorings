/-
At a first violating size every binary merger at the offending frame costs one.
-/
import FracDenom.MergerPeel

open Finset SimpleGraph
namespace FracDenom.Merger


open Witness Majority
open scoped Classical
variable {X I Ω : Type} [Fintype I] [Fintype Ω]
variable {F : (X → I) → Finset Ω} {U P Q R S T : Finset X} {t : ℕ}
variable {f g : Frame X I} {i j k : I} {x y z u v : X} {σ τ : Equiv.Perm I}
variable [Fintype X]


def Smaller (U : Finset X) (t : ℕ) (F : (X → I) → Finset Ω) :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∀ σ, ceiling (joinAt F x y σ) (U.erase y) ≤ t+1

structure Bad (U : Finset X) (t : ℕ) (F : (X → I) → Finset Ω) (f : Frame X I) :
    Prop extends System U t F where
  reduced : Smaller U t F
  large : t+2 ≤ bill F f U

theorem Bad.fails (p : Bad U t F f) : t+2 ≤ ceiling F U := p.large.trans (bill_le F f U)

theorem Bad.tight (p : Bad U t F f) (hx : x ∈ U) (hy : y ∈ U) (h : x ≠ y) :
    bill F f U = t+2 ∧ one F x f + one F y f = face F f {x,y} + 1 := by
  have low := p.large
  have up := (bill_le _ f _).trans (p.reduced x hx y hy h (ratio f x y))
  rw [peel F f hx h] at up
  have he : bill F f U = one F x f + one F y f + bill F f (others U x y) :=
    peel_sum (fun z => one F z f) hx hy h
  have := p.pair h f
  omega

theorem Bad.no_raise (p : Bad U t F f) (hx : x ∈ U) (hy : y ∈ U) (h : x ≠ y)
    (σ : Equiv.Perm I) : one F x (turn f {y} σ) ≤ one F x f := by
  by_contra! hn
  have he := p.increase (P:={x}) (Q:={y}) (by simp [h]) hn
  rw [singleton_union] at he
  have hv := (p.tight hx hy h).2
  unfold one at hv
  omega

theorem System.trivial_bound (p : System U t F) (f : Frame X I) (hc : U.card ≤ 1) :
    bill F f U = t := by
  by_cases h : U.Nonempty
  · obtain ⟨x,hx⟩ := card_eq_one.mp (le_antisymm hc (card_pos.mpr h))
    subst U
    simpa [bill,one] using p.full f (Subset.refl {x})
  rw [not_nonempty_iff_eq_empty.mp h] at p ⊢
  have := p.lower f
  simp [bill] at this ⊢
  omega

end FracDenom.Merger
