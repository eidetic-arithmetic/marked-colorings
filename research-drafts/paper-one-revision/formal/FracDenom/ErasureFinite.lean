/-
A bounded test for the entire proposed sequence. The bound
counts vertices in the explicit product, never in an unknown
witness. No test for eventual equality is left to perform.
-/
import FracDenom.ErasureProduct

open Finset SimpleGraph
namespace FracDenom.Erasure
open Swing Palettes

variable {p a b : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
    (h : Step f p) (hl : ∀ s, a*s ≤ b*f s)

include h in
theorem reduce_left (y : ℕ) (he : ∀ x < 2*p, f (x+y) ≤ f x + f y) (x : ℕ) :
    f (x+y) ≤ f x + f y := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hx : x < 2*p
    · exact he _ hx
    have := h.pos
    have hh := ih (x-p) (by omega)
    have h₁ := h.shift (x-p) (by omega)
    have h₂ := h.shift (x-p+y) (by omega)
    rw [Nat.sub_add_cancel (by omega : p ≤ x)] at h₁
    rw [show x-p+y+p=x+y by omega] at h₂
    omega

include h in
theorem series {V : Type} [Fintype V] {G : SimpleGraph V}
    (he : ∀ s ≤ 4*p, foldPrice G s = f s) : PriceSeries f := by
  refine ⟨h.zero,fun x y => reduce_left h y (fun u hu => ?_) x⟩
  rw [add_comm u,add_comm (f u)]
  apply reduce_left h
  intro v hv
  rw [← he v (by omega),← he u (by omega),← he (v+u) (by omega)]
  exact (foldPrice.series G).add _ _

theorem from_pieces {V : Type} [Fintype V] (v : V) {G : SimpleGraph V}
    (hf : PriceSeries f) (he : ∀ s ≤ atomBound (Fintype.card V), f s ≤ foldPrice G s)
    (s : ℕ) : f s ≤ foldPrice G s := by
  classical
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases eq_zero_or_pos s with rfl|hs
    · rw [hf.zero]
      exact Nat.zero_le _
    obtain ⟨t,⟨ht,hh⟩,hl,hb⟩ := foldPrice.pieces v G s hs
    have hu := (hf.add t (s-t)).trans (Nat.add_le_add (ih _ hl) (he (s-t) (by omega)))
    rwa [Nat.add_sub_of_le ht,← hh] at hu

def rangeBound (p N : ℕ) := max (4*p) (atomBound N)

theorem finite_test (hu : ∀ s, s ≤ f s) : Price f ↔
    ∀ s ≤ rangeBound p (Fintype.card (Point (layer h (none p) hl))),
      foldPrice (product h (none p) hl) s = f s := by
  rw [recognizes h hl]
  refine ⟨fun he _ _ => he _,fun he s => ?_⟩
  obtain ⟨v⟩ := inhabited h (none p) hl hu
  exact le_antisymm (fits h _ hl _ (notMem_empty _))
    (from_pieces v (series h (G := product h (none p) hl)
      (fun _ hs => he _ (le_max_of_le_left hs)))
      (fun _ hs => (he _ (le_max_of_le_right hs)).ge) s)

end FracDenom.Erasure
