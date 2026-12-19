/-
Eliminate the auxiliary palette size in the signal-loss
inequality. The coefficient D(9D+4) is r^2-t for r=3D+1
and t=2D+1.
-/
import FracDenom.LadderSignal

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned)

noncomputable def base (D : ℕ) : ℝ := 2+1/(3*(D:ℝ)+1)
noncomputable def lo (D : ℕ) (c : ℝ) := 2+((3*D+1)*c-2)/(D*(9*D+4)*c+1)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : Slots V}
    {D k a n d : ℕ}

theorem coefficient (h : HasFold G (k-a) n) : fracChromaticNumber G * ((k:ℝ)-a) ≤ n := by
  have hg := Theta.nonneg G
  rcases lt_or_ge a k with hu|hu
  · have hp : 0 < k-a := by omega
    have hh := (le_div_iff₀ (by exact_mod_cast hp)).mp (h.ratio hp)
    rwa [Nat.cast_sub hu.le] at hh
  · have he : (k:ℝ) ≤ a := by exact_mod_cast hu
    exact (mul_nonpos_of_nonneg_of_nonpos hg (sub_nonpos.mpr he)).trans (by positivity)

theorem price_read (ha : k ≤ (3*D+1)*d) (h : HasFold G (k-(D*d+3*D*((3*D+1)*d-k))) (2*k+d)) :
    fracChromaticNumber G * ((3*(D:ℝ)+1)*k-D*(9*D+4)*d) ≤ 2*k+d := by
  have hu := coefficient h
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub ha] at hu
  push_cast at hu
  convert hu using 2
  ring

variable [Nonempty V]

theorem lower (hd : 0 < D) (G : SimpleGraph V) (t : Slots V) :
    max (base D) (lo D (fracChromaticNumber G)) ≤ fracChromaticNumber (net D G t) := by
  obtain ⟨k,hk,⟨n,h,he⟩,_⟩ := small_tight_fold (net D G t)
  obtain ⟨d,rfl,ha,hf⟩ := read_fold hd h
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hh : (k:ℝ) ≤ (3*(D:ℝ)+1)*d := by exact_mod_cast ha
  have hg := Theta.nonneg G
  have hb := price_read ha hf
  push_cast at he
  apply max_le
  · unfold base
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hk'
    linarith [congrArg (fun z : ℝ => z*(3*D+1)) he]
  · unfold lo
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hk'
    linarith [congrArg (fun z : ℝ => z*((D:ℝ)*(9*D+4)*fracChromaticNumber G+1)) he]

end FracDenom.Ladder
