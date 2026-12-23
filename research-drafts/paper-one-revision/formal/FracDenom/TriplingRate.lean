/-
Multiples of one attaining fold determine the rate and all the other attaining folds.
-/
import FracDenom.TriplingLaw

open Finset SimpleGraph
namespace FracDenom.Tripling


open Base3 Higher Levels
open Doubling (fee StrictAt allowance)
open scoped Classical
variable {n k m t d q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
variable {C : Finset (Fin n)} {r : V} {P : ℕ → Prop} {f : ℕ → ℕ}

theorem Tripled.form (p : Tripled n P f) (g : 9 ≤ n) (h : 0 < k) (u : d ≤ 2) :
    f (3*k-d) = n*k-2*d + fee P k := by
  have a : Slot k (3*k-d) := by unfold Slot; omega
  have b := a.form g
  rw [p a]
  omega

theorem Tripled.add (p : Tripled n P f) (g : 9 ≤ n) (z : PriceSeries f) :
    ∀ i j, P i → P j → P (i+j) := by
  intro i j a b
  rcases eq_zero_or_pos i with rfl|u
  · simpa using b
  rcases eq_zero_or_pos j with rfl|v
  · simpa using a
  have s := z.add (3*i) (3*j)
  rw [← mul_add,(p.zero g u).mpr a,(p.zero g v).mpr b,← mul_add] at s
  have w : 0 < i+j := by omega
  apply (p.zero g w).mp
  exact le_antisymm s (by rw [p.top g w]; omega)

variable [Fintype V] [DecidableEq V]

theorem Tripled.ratio (p : Tripled n P (foldPrice G)) (g : 9 ≤ n) (l : 0 < t)
    (a : TightFold G t) : 3 * foldPrice G t = n*t := by
  have b := p.top g l
  have c := p.top g (show 0 < 2*t by omega)
  rw [foldPrice.mult a] at b
  rw [← mul_assoc,foldPrice.mult a,mul_left_comm] at c
  have j : fee P (2*t) ≤ 1 := by unfold fee; split <;> omega
  norm_num at c
  omega

theorem Tripled.rate (p : Tripled n P (foldPrice G)) (g : 9 ≤ n) :
    fracChromaticNumber G = n / (3:ℝ) := by
  obtain ⟨t,l,a,-⟩ := small_tight_fold G
  have j : 3 * (foldPrice G t : ℝ) = (n:ℝ) * t := by exact_mod_cast p.ratio g l a
  rw [foldPrice.tight_iff.mp a,← mul_assoc] at j
  have m := mul_right_cancel₀ (by positivity : (t:ℝ) ≠ 0) j
  exact (eq_div_iff (by norm_num : (3:ℝ) ≠ 0)).mpr (by rwa [mul_comm])

theorem Tripled.attain (p : Tripled n P (foldPrice G)) (g : 9 ≤ n) (l : 0 < t) :
    TightFold G t ↔ ∃ i, 0 < i ∧ P i ∧ t = 3*i := by
  rw [← p.tight g l]
  refine ⟨p.ratio g l,fun a => ?_⟩
  rw [foldPrice.tight_iff,p.rate g]
  have j : 3 * (foldPrice G t : ℝ) = (n:ℝ) * t := by exact_mod_cast a
  linarith

end FracDenom.Tripling
