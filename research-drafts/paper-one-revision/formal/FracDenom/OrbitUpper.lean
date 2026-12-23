/-
Any sufficiently short interval above the threshold retains all strict budgets through a prescribed cutoff.
-/
import FracDenom.OrbitIndependence

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}


theorem above (d : Ratio n k) (hu : q*k < h*n) (hs : 0 < s) :
    q*s < h*roundUp n k s := by
  apply lt_of_mul_lt_mul_left _ d.den.le
  have hh := Nat.mul_lt_mul_of_pos_right hu hs
  have hv := Nat.mul_le_mul_left h ((rounded d.den).mp (le_refl (roundUp n k s)))
  rw [mul_comm q k,mul_assoc,mul_assoc] at hh
  rw [mul_left_comm h k] at hv
  exact hh.trans_le hv

theorem on_left (d : Ratio n k) (hu : q*k < h*n) (hs : 0 < s) (ht : h*a = q*s+1)
    (hl : n*s ≤ k*a) : roundUp n k s = a := by
  have he := above d hu hs
  exact ((rounded d.den).mpr hl).antisymm
    (Nat.le_of_mul_le_mul_left (by rw [ht]; exact he) (by
      by_contra! hv
      simp [show h = 0 by omega] at ht))

theorem closer (hq : 2*h < q) (hh : 0 < h) (L : ℕ) :
    ∃ n k, Ratio n k ∧ q*k < h*n ∧
      ∀ s, 0 < s → s ≤ L → roundUp n k s = q*s/h+1 := by
  let M := h*(L+1)
  have hm : L+1 ≤ M := Nat.le_mul_of_pos_left _ (by omega)
  have hv : 0 < M := by omega
  have hd : 0 < h := hh
  have hc : Nat.Coprime (q*M+1) M := Farey.coprime
    (show (q*M+1)*1 = q*M+1 by simp)
  have d : Ratio (q*M+1) (h*M) := by
    refine ⟨Nat.mul_pos hd hv,?_,(hc.of_dvd_right (dvd_mul_right h (L+1))).mul_right hc⟩
    rw [← mul_assoc]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hq.le)
  have he : q*(h*M) < h*(q*M+1) := by rw [mul_left_comm q,Nat.mul_succ]; omega
  refine ⟨_,_,d,he,fun s hs hl => ?_⟩
  have ht (m : ℕ) : q*s/h+1 ≤ m ↔ q*s < h*m := by
    rw [mul_comm h,← Nat.div_lt_iff_lt_mul hd]; rfl
  refine le_antisymm ((rounded d.den).mpr ?_) ((ht _).mpr (above d he hs))
  have hu := Nat.mul_le_mul_left M ((ht _).mp le_rfl)
  rw [Nat.mul_succ,mul_left_comm M h] at hu
  rw [Nat.succ_mul,mul_assoc,mul_left_comm q,mul_assoc h M]
  omega

end FracDenom.Orbit
