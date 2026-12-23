/-
Each odd denominator realizes the largest possible set of
folds at once. It attains the upper bound on loose tests.
-/
import FracDenom.PentagonImplication

open Finset SimpleGraph
namespace FracDenom.Pentagon
open Swing Interpolation Rings

variable {a b p t m n s r : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

open CeilingTests

abbrev quota (r : ℕ) := roundUp (size r) (fold r)

theorem valid (r : ℕ) : Ratio (size r) (fold r) :=
  ⟨by unfold fold; omega,width _,
    Farey.coprime (show size r*2 = 5*fold r+1 by unfold size fold; omega)⟩

theorem strict (r : ℕ) (s : ℕ) (hs : 0 < s) : 5*s < 2*quota r s := by
  have hi := (rounded (valid r).den).mp (le_refl (quota r s))
  have he : 2*(size r*s) = fold r*(5*s)+s := by unfold size fold; ring
  apply Nat.lt_of_mul_lt_mul_left (a := fold r)
  rw [mul_left_comm (fold r) 2]
  omega

theorem low (r : ℕ) : 2*quota r t = 5*t+1 ↔ Odd t ∧ t ≤ fold r := by
  constructor
  · intro h
    obtain ⟨b,rfl,hb⟩ := one h
    refine ⟨⟨b,rfl⟩,?_⟩
    have hv := (rounded (valid r).den).mp hb.le
    unfold size at hv
    unfold fold at hv ⊢
    nlinarith
  rintro ⟨⟨b,rfl⟩,h⟩
  have hu : quota r (2*b+1) ≤ 5*b+3 := by
    apply (rounded (valid r).den).mpr
    unfold size fold at *
    nlinarith
  have := strict r (2*b+1) (by omega)
  omega

theorem odd (u : Universal (quota r) E) (ht : t ∈ E) : Odd t ∧ t ≤ fold r := by
  have h := necessary (valid r) u ht
  have hl := h.small (valid r)
  have hp := Low.Input.pos_fold (t := t)
    ⟨(minimum (valid r)).scale,u.bump_price ht⟩
  refine ⟨?_,hl⟩
  rcases Nat.even_or_odd t with ⟨s,rfl⟩|h
  · unfold fold at hl
    have hv := ((characterize (valid r).den).mp h).1
    unfold fold size at hv
    rw [show s+s=2*s by omega,even_error (by omega) (by omega)] at hv
    omega
  exact h

theorem classify (r : ℕ) (E : Finset ℕ) :
    Universal (quota r) E ↔ ∀ t ∈ E, Odd t ∧ t ≤ fold r :=
  ⟨fun u _ ht => odd u ht,
    fun he => independent (Price.circle (valid r)) (strict r)
      (fun t ht => (low r).mpr (he t ht))⟩

theorem sharp (r : ℕ) : ∃ E : Finset ℕ, E.card = r ∧ (∀ t ∈ E, ¬ fold r ∣ t) ∧
    Universal (quota r) E ∧ Universal (quota r) (insert (fold r) E) := by
  obtain ⟨E,he,_,hu,hh⟩ := many r
  have h (t) (ht : t ∈ E) : Odd t ∧ t ≤ fold r := ((hh t).mp ht).imp_right le_of_lt
  refine ⟨E,he,hu,(classify ..).mpr h,(classify ..).mpr ?_⟩
  intro t ht
  rcases mem_insert.mp ht with rfl|e
  · exact ⟨⟨r,rfl⟩,le_rfl⟩
  exact h t e

end FracDenom.Pentagon
