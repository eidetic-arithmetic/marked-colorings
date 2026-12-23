/-
Excess one at fixed fractional price. The largest admissible
order is controlled by the gap above five halves.
-/
import FracDenom.PentagonCeiling
import FracDenom.CeilingValues

open Finset SimpleGraph
namespace FracDenom.Pentagon
open Swing Interpolation Rings

variable {a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
variable {k : ℕ} {V J : Type} [Fintype V] {G : SimpleGraph V} {e : J → V × V}
    {U : Finset J → Set ℕ}
open Diagram

def band (p k : ℕ) := (range (k+1)).filter (fun s => Odd s ∧ (2*p-5*k)*s ≤ k)

theorem in_band (h : 5*k < 2*p) : s ∈ band p k ↔ Odd s ∧ (2*p-5*k)*s ≤ k := by
  refine ⟨fun hs => (mem_filter.mp hs).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left s
    (show 0 < 2*p-5*k by omega)).trans e.2))

theorem above (d : Ratio p k) (h : 5*k < 2*p) (hs : 0 < s) :
    5*s < 2*roundUp p k s := by
  have h₁ := Nat.mul_lt_mul_of_pos_right h hs
  have h₂ := (rounded d.den).mp (le_refl (roundUp p k s))
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  nlinarith

theorem on_band (d : Ratio p k) (h : 5*k < 2*p) (s : ℕ) :
    2*roundUp p k s = 5*s+1 ↔ s ∈ band p k := by
  rw [in_band h,Nat.sub_mul]
  constructor
  · intro he
    obtain ⟨b,hs,_⟩ := one he
    have hl := (rounded d.den).mp (le_refl (roundUp p k s))
    refine ⟨⟨b,hs⟩,Nat.sub_le_iff_le_add.mpr ?_⟩
    nlinarith [congrArg (k * ·) he]
  rintro ⟨⟨b,rfl⟩,hv⟩
  rw [Nat.sub_le_iff_le_add] at hv
  have hu : roundUp p k (2*b+1) ≤ 5*b+3 := (rounded d.den).mpr (by nlinarith)
  have := above d h (show 0 < 2*b+1 by omega)
  omega

theorem free (d : Ratio p k) (h : 5*k < 2*p) :
    Universal (roundUp p k) (band p k) :=
  independent (Price.circle d) (fun _ hs => above d h hs)
    (fun t ht => (on_band d h t).mpr ht)

variable [DecidableEq V]

theorem price_bound (d : Ratio p k) (h : fracChromaticNumber G = (p:ℝ)/k) (s : ℕ) :
    roundUp p k s ≤ foldPrice G s := by
  have he := foldPrice.lower G s
  rw [h,div_mul_eq_mul_div,div_le_iff₀ (by exact_mod_cast d.den : (0:ℝ) < k),mul_comm _ (k:ℝ)] at he
  apply (rounded d.den).mpr
  exact_mod_cast he

end FracDenom.Pentagon
