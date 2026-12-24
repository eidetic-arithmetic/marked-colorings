/-
Scale a fixed observed overlap until the charge by the common neighborhood is exact.
-/
import FracDenom.NeighborhoodJoin
import FracDenom.PricePeriod

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open scoped Classical
variable {G : SimpleGraph V} {x y u v : V}

variable [Fintype V] [DecidableEq V] {p q k a : ℝ}


lemma scale_rate (ne : x ≠ y) (c : pairCount G x y s n z) (hs : 0 < s) (l : 2*s ≤ n)
    (h : TightFold (core G x y) (s*z)) (r : (n : ℝ) = p*s) (u : (z : ℝ) = a*s) :
    2*(p-1)*(fracChromaticNumber (G ⊔ edge x y) - p) ≤
      a*(p+fracChromaticNumber (core G x y)-a) := by
  obtain ⟨m,w,e⟩ := h
  have lt : 0 < length n s*s := by
    unfold length
    have : 0 < n-s := by omega
    positivity
  have b := (realign ne c l w).ratio lt
  have o := small_count c
  have hr : (0:ℝ) < s := by exact_mod_cast hs
  rw [le_div_iff₀ (by exact_mod_cast lt)] at b
  unfold length at b
  simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_sub (show z ≤ n by omega),
    Nat.cast_sub (show s ≤ n by omega),e,r,u] at b
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (s:ℝ)^2 by positivity)
  linarith only [b]

theorem from_overlap (ne : x ≠ y) (c : pairCount G x y s n z) (hs : 0 < s) (l : 2*s ≤ n)
    (r : (n : ℝ) = p*s) (u : (z : ℝ) = a*s) :
    2*(p-1)*(fracChromaticNumber (G ⊔ edge x y) - p) ≤
      a*(p+fracChromaticNumber (core G x y)-a) := by
  obtain ⟨j,hj,t,_⟩ := small_tight_fold (core G x y)
  refine scale_rate ne (repeat_count c j) (by positivity) ?_ ?_ ?_ ?_
  · rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ l
  · rw [mul_comm j z,← mul_assoc]
    exact t.times _
  · push_cast
    rw [r,mul_left_comm]
  · push_cast
    rw [u,mul_left_comm]

end FracDenom.Neighborhood
