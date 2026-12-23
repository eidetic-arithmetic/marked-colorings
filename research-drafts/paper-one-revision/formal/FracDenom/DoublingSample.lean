/-
A divisibility obstruction at some multiple of each small fold forces a large determinant.
-/
import FracDenom.DoublingPrices
import FracDenom.ForcingScale
import FracDenom.HigherParity

open Finset SimpleGraph
namespace FracDenom.Doubling

open Base3 Higher Levels
variable {c b k t s q L : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

variable [Fintype V]

theorem sampled (h : ∀ i, 0 < i → i ≤ L → ∃ a, ¬a ∣ foldPrice G (a*i)) :
    (L+1)^2 ≤ Fintype.card V ^ Fintype.card V := by
  classical
  obtain ⟨p,u,v,w⟩ := small_tight_fold G
  have hp : L < p := by
    by_contra! j
    obtain ⟨a,d⟩ := h p u j
    rw [foldPrice.mult v] at d
    exact d (dvd_mul_right ..)
  exact (Nat.pow_le_pow_left hp 2).trans w

theorem even_sample (h : ∀ i, 0 < i → i ≤ L → ¬2 ∣ foldPrice G (2*i)) :
    (L+1)^2 ≤ Fintype.card V ^ Fintype.card V :=
  sampled fun i p l => ⟨2,h i p l⟩

def PrefixAt (c L : ℕ) (G : SimpleGraph V) :=
  ∀ i ≤ L, foldPrice G i = fees c (alternate c) i

theorem PrefixAt.lower (h : PrefixAt c L G) :
    (L/2+1)^2 ≤ Fintype.card V ^ Fintype.card V := by
  apply even_sample (G:=G)
  intro i p l
  rw [h (2*i) (by omega),fees,alternate,ite_eq_right (by omega : 2*i ≠ 0),
    ite_eq_left (dvd_mul_right ..),mul_left_comm]
  omega

theorem PrefixAt.cost (hc : 3 ≤ c) (hp : 0 < L) (h : PrefixAt c L G) :
    forcingSize (L/2+1) ≤ 4 * (Fintype.card V : ℝ) := by
  have v := (HasFold.each G 1).bound
  rw [h 1 hp,fees] at v
  apply forcingSize_lower _ (by omega) h.lower
  rw [mul_one,one_mul] at v
  omega

end FracDenom.Doubling
