/-
The permanent histogram test has order at most exponential in
the required separation. The multiplier and release threshold
are fixed before choosing the girth.
-/
import FracDenom.MixedProject

open Finset SimpleGraph
namespace FracDenom.Mixed
open Tables Rings Girth Distant

theorem exponential (p k L m : ℕ) :
    ∃ A B : ℕ, ∀ g N : ℕ,
      (N:ℝ) ≤ (m:ℝ)*2*((Distant.order p (g+2) m:ℝ)+budget p k 1 L*layers p (g+2)) →
        N ≤ A*B^g := by
  let a := p * limit (p+1) + 1
  let b := 30*p * limit (width p) + 1
  let C := ⌈budget p k 1 L⌉₊
  refine ⟨m*2*(Distant.order p 2 m+C*layers p 2),max a b,fun g N hN => ?_⟩
  have h₁ : Distant.order p (g+2) m ≤ Distant.order p 2 m * (max a b)^g := by
    have e : Distant.order p (g+2) m = Distant.order p 2 m * a^g := by
      unfold Distant.order copies a
      rw [pow_add]
      ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_left _ _) _)
  have h₂ : layers p (g+2) ≤ layers p 2 * (max a b)^g := by
    have e : layers p (g+2) = layers p 2 * b^g := by
      unfold layers copies b
      rw [pow_add]
      ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (le_max_right _ _) _)
  have h₃ : N ≤ m*2*(Distant.order p (g+2) m + C*layers p (g+2)) := by
    have he : budget p k 1 L ≤ (C:ℝ) := Nat.le_ceil _
    exact_mod_cast hN.trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)) _) (by positivity))
  rw [mul_assoc (m*2),add_mul,mul_assoc C]
  exact h₃.trans (Nat.mul_le_mul_left _ (Nat.add_le_add h₁ (Nat.mul_le_mul_left _ h₂)))

variable {I M J V : Type} [Fintype I] [Fintype M] [DecidableEq M] [Fintype J]
    [Fintype V] [DecidableEq V] {p k L g : ℕ} {D : Family J M} {A : ListOf p k D I}
    {G : SimpleGraph V} {a : M → V} {e : J → V × V}

theorem frame (h : Machine A (g+2) L G e a) :
    Interpolation.Frame (Diagram.select G e univ) a g (Distant.quota p+1) := by
  have hc := (h.run univ).connected
  refine ⟨hc,h.degree,le_trans ?_ h.wide,fun i j hij => ?_⟩
  · exact_mod_cast Nat.le_succ (g+1)
  exact Critical.Place.far (D := Distant.quota p + 1)
    ⟨hc,h.marks.ne hij,(h.extra i j).1,h.degree,(h.extra i j).2.2⟩

end FracDenom.Mixed
