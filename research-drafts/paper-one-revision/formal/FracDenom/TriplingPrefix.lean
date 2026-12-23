/-
An endpoint comparison delays every attaining fold. Sparse parity samples also suffice for the order bound.
-/
import FracDenom.TriplingClassify

open Finset SimpleGraph
namespace FracDenom.Tripling


open Base3 Higher Levels
open Doubling (fee StrictAt allowance)
open scoped Classical
variable {n k m t d q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {C : Finset (Fin n)} {r : V} {P : ℕ → Prop} {f : ℕ → ℕ}

def Miss (n L : ℕ) (f : ℕ → ℕ) :=
  ∀ ⦃k t⦄, Slot k t → k ≤ L → f t = cost n k t + 1

def Above (n : ℕ) (f : ℕ → ℕ) :=
  ∀ ⦃k t⦄, Slot k t → cost n k t < f t

theorem Miss.top (p : Miss n L f) (g : 9 ≤ n) (h : 0 < L) :
    f (3*L) = n*L + 1 := by
  rw [p (Tripling.top h) le_rfl,full g]

theorem Miss.six (p : Miss n L f) (g : 9 ≤ n) (h : 0 < t) (s : t ≤ L/2) :
    ¬2 ∣ f (6*t) := by
  rw [show 6*t = 3*(2*t) by omega,p (Tripling.top (by omega : 0 < 2*t)) (by omega),
    full g,mul_left_comm]
  omega

variable [Fintype V]

theorem odd_six (h : ∀ i, 0 < i → i ≤ L → ¬2 ∣ foldPrice G (6*i)) :
    (L+1)^2 ≤ Fintype.card V ^ Fintype.card V :=
  Doubling.sampled fun i p l => ⟨6,fun b =>
    h i p l (dvd_trans (by decide : 2 ∣ 6) b)⟩

theorem Miss.sparse (p : Miss n L (foldPrice G)) (g : 9 ≤ n) :
    (L/2+1)^2 ≤ Fintype.card V ^ Fintype.card V :=
  odd_six fun _ => p.six g

theorem Miss.vertices (p : Miss n L (foldPrice G)) (g : 9 ≤ n) (h : 0 < L) :
    n-3 ≤ Fintype.card V := by
  have i := (HasFold.each G 1).bound
  rw [one_mul,p (show Slot 1 1 by unfold Slot; decide) h,cost,mul_one] at i
  omega

variable [DecidableEq V]

theorem Miss.delay (p : Miss n L (foldPrice G)) (g : 9 ≤ n) (h : 0 < L)
    (b : 0 < t) (a : TightFold G t) : 3*L ≤ t := by
  by_contra! j
  have i := slot b
  have u : n*t + 3 ≤ 3*foldPrice G t := by
    rw [p i (by omega),mul_add,i.scale g]
    omega
  have v := (foldPrice.series G).mult_le t (3*L)
  rw [mul_comm t (3*L),foldPrice.mult a,p.top g h] at v
  have w := Nat.mul_le_mul_left L u
  nlinarith

omit [DecidableEq V] in
theorem Miss.lower (p : Miss n L (foldPrice G)) (g : 9 ≤ n) (h : 0 < L) :
    (3*L)^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨t,l,a,w⟩ := small_tight_fold G
  exact (Nat.pow_le_pow_left (p.delay g h l a) 2).trans w

omit [DecidableEq V] in
theorem Miss.cost (p : Miss n L (foldPrice G)) (g : 9 ≤ n) (h : 0 < L) :
    forcingSize (3*L) ≤ 4 * (Fintype.card V : ℝ) :=
  forcingSize_lower (by have := p.vertices g h; omega) (by omega) (p.lower g h)

end FracDenom.Tripling
