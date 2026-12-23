/-
The inverse scale is necessary for a price gap, a prescribed
first tight fold, or the first failure of a price comparison.
-/
import FracDenom.DialsPrice

open SimpleGraph
namespace FracDenom.Dials
open Base3

variable {V W : Type} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V} {v u L N g d q : ℕ}

theorem small_gap [DecidableEq V] (hl : 0 < L)
    (ha : 3 < fracChromaticNumber G) (hb : fracChromaticNumber G ≤ 3 + 1/(L:ℝ)) :
    L^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨s,hs,ht,he⟩ := small_tight_fold G
  have hh : fracChromaticNumber G = (↑(foldPrice G s:ℤ):ℝ)/s := by
    rw [eq_div_iff (by positivity)]
    simpa using (foldPrice.tight_iff.mp ht).symm
  have hd := denom_ge (b := 3) (ε := 1/(L:ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hb) hs hh
  rw [one_div_mul_eq_div,one_le_div (by positivity : (0:ℝ) < L)] at hd
  exact (Nat.pow_le_pow_left (by exact_mod_cast hd : L ≤ s) 2).trans he

theorem first_bound [DecidableEq V] (hv : 0 < v) (h : Guard.Runs G x y (ray u v) L d g) :
    v^2 ≤ Fintype.card V ^ Fintype.card V := by
  obtain ⟨s,hs,ht,he⟩ := small_tight_fold G
  have hq := foldPrice.tight_iff.mp ht
  rw [(fixed h).price hv] at hq
  have hh : HasFold G s (3*s) := (by exact_mod_cast hq : foldPrice G s = 3*s) ▸ foldPrice.has G s
  have hd := (ray_fold ..).mp (h.valid.mp hh)
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd hs hd) 2).trans he

theorem atom_scale (hn : 0 < N) (hq : 0 < q) (h : q ≤ atomBound N) :
    forcingSize q ≤ 16*N := by
  have hp : 2^N+1 ≤ 4^N := by
    have : 1 ≤ 2^N := show 0 < 2^N by positivity
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) (show N+1 ≤ 2*N by omega)
    rw [pow_succ,pow_mul,show (2:ℕ)^2 = 4 by decide] at hh
    omega
  have hb : (LPBasis.rayBound N)^2 ≤ N^N := by rw [sq]; exact Nat.sqrt_le _
  have ha : q^2 ≤ (4*N)^(4*N) := by
    calc
      q^2 ≤ (4^N * LPBasis.rayBound N)^2 :=
        Nat.pow_le_pow_left (h.trans (Nat.mul_le_mul_right _ hp)) _
      _ ≤ (4^N)^2 * N^N := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hb
      _ = (4^2*N)^N := by rw [← pow_mul,mul_comm N,pow_mul,mul_pow]
      _ ≤ ((4*N)^2)^N := Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ (4*N)^(4*N) := by
        rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := forcingSize_lower (by omega : 2 ≤ 4*N) hq ha
  push_cast at this
  linarith

theorem first_failure (a : V) (hq : 0 < q) (ht : foldPrice G q < foldPrice H q)
    (he : ∀ s, 0 < s → s < q → foldPrice H s ≤ foldPrice G s) :
    forcingSize q ≤ 16*Fintype.card V :=
  atom_scale (Fintype.card_pos_iff.mpr ⟨a⟩) hq (Solo.price_cutoff a ht he)

end FracDenom.Dials
