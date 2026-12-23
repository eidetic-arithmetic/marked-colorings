/-
At any fixed fractional price on the strict side, the admissible folds of excess one form an initial segment of one progression.
-/
import FracDenom.ClockFit
import FracDenom.PentagonMatching

open Finset SimpleGraph
namespace FracDenom.OddPal
open Swing Interpolation Rings

variable {h a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}
variable {k : ℕ} {V J : Type} [Fintype V] {G : SimpleGraph V} {e : J → V × V}
    {U : Finset J → Set ℕ}
open Diagram

noncomputable def band (h p k : ℕ) :=
  open Classical in (range (k+1)).filter
    (fun s => (∃ a, s = fold h a) ∧ (h*p-period h*k)*s ≤ k)

theorem in_band (hv : period h*k < h*p) :
    s ∈ band h p k ↔ (∃ a, s = fold h a) ∧ (h*p-period h*k)*s ≤ k := by
  classical
  unfold band
  refine ⟨fun hs => (mem_filter.mp hs).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_mul_of_pos_left s
    (show 0 < h*p-period h*k by omega)).trans e.2))

theorem fold_pos (hp : 3 ≤ h) (a : ℕ) : 0 < fold h a := by unfold fold; omega

theorem fold_strict (hp : 3 ≤ h) : StrictMono (fold h) :=
  fun _ _ he => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left he (by omega : 0 < h)) _

theorem above (d : Ratio p k) (hv : period h*k < h*p) (hs : 0 < s) :
    period h*s < h*roundUp p k s := by
  have h₁ := Nat.mul_lt_mul_of_pos_right hv hs
  have h₂ := Nat.mul_le_mul_left h ((rounded d.den).mp (le_refl (roundUp p k s)))
  apply Nat.lt_of_mul_lt_mul_left (a := k)
  rw [mul_left_comm k,← mul_assoc]
  exact h₁.trans_le (by simpa only [mul_assoc,mul_left_comm,mul_comm] using h₂)

theorem excess_iff (hp : 0 < h) (he : h*n = period h*s+1) :
    p*s ≤ k*n ↔ (h*p-period h*k)*s ≤ k := by
  rw [Nat.sub_mul,Nat.sub_le_iff_le_add,← Nat.mul_le_mul_left_iff hp,← mul_assoc h p s,
    mul_left_comm h k n,he,mul_add,mul_one,add_comm k,mul_left_comm k,← mul_assoc (period h)]

theorem on_band (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p) (s : ℕ) :
    h*roundUp p k s = period h*s+1 ↔ s ∈ band h p k := by
  rw [in_band hv]
  constructor
  · intro he
    obtain ⟨b,hs,_⟩ := one hp he
    exact ⟨⟨b,hs⟩,(excess_iff (by omega) he).mp ((rounded d.den).mp le_rfl)⟩
  rintro ⟨⟨b,rfl⟩,hl⟩
  have he := excess (by omega : 0 < h) b
  have hu : roundUp p k (fold h b) ≤ size h b :=
    (rounded d.den).mpr ((excess_iff (by omega) he).mpr hl)
  have := above d hv (fold_pos hp b)
  have := Nat.mul_le_mul_left h hu
  omega

theorem free (hp : 3 ≤ h) (d : Ratio p k) (hv : period h*k < h*p) :
    Universal (roundUp p k) (band h p k) :=
  independent hp (Price.circle d) (fun _ hs => above d hv hs)
    (fun t ht => (on_band hp d hv t).mpr ht)

end FracDenom.OddPal
