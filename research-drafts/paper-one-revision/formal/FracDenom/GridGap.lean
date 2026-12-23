/-
A last gap measured on the denominator grid controls every eventual
shift for a graph which attains the rounded price off the grid.
-/
import FracDenom.CircleMonoid
import FracDenom.PriceBound

open SimpleGraph
namespace FracDenom
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p k s t d w T q : ℕ}

def GridGap (G : SimpleGraph V) (k t : ℕ) : Prop :=
  ¬ TightFold G (k*t) ∧ ∀ u > t, TightFold G (k*u)

theorem GridGap.divides (e : GridGap G k t) : tightGcd G ∣ k := by
  have h1 := (e.2 (t+1) (by omega)).gcd
  have h2 := (e.2 (t+1+1) (by omega)).gcd
  rw [Nat.mul_succ] at h2
  exact (Nat.dvd_add_right h1).mp h2

theorem GridGap.bound (e : GridGap G k t) (a : V) :
    k*t < priceBound (Fintype.card V) :=
  lt_of_not_ge fun he => e.1 ((foldPrice.tight_by_size a he).mpr (dvd_mul_of_dvd_left e.divides _))

namespace Rings
variable (h : Ratio p k) {A : ℕ → Prop} [DecidablePred A] (c : Curve p k A G)
    (gap : GridGap G k t)
include h c gap

theorem after_gap (hs : k*t < s) : foldPrice G s = roundUp p k s := by
  by_cases hd : k ∣ s
  · obtain ⟨u,rfl⟩ := hd
    have he : t < u := Nat.lt_of_mul_lt_mul_left hs
    rw [rounded_mul h.den]
    exact (tight_at h c.chi _).mp (gap.2 u he)
  · simp [c.at_order,hd]

theorem grid_onset (hd : 0 < d) :
    Shifts (foldPrice G) T d w ↔ k*t < T ∧ k*w = p*d := by
  constructor
  · intro he
    have hh := (foldPrice.necessary he).1
    rw [c.chi,div_mul_eq_mul_div] at hh
    have hw : k*w = p*d := by
      rw [mul_comm]
      exact_mod_cast (eq_div_iff (by exact_mod_cast h.den.ne' : (k:ℝ) ≠ 0)).mp hh
    refine ⟨?_,hw⟩
    by_contra! ht
    have h1 := he (k*t) ht
    obtain ⟨u,rfl⟩ := h.reduced.symm.dvd_of_dvd_mul_left
      (show k ∣ p*d from hw ▸ dvd_mul_right k w)
    have hu : 0 < u := Nat.pos_of_mul_pos_left hd
    rw [← mul_add,(tight_at h c.chi _).mp (gap.2 _ (by omega)),mul_add] at h1
    rw [mul_left_comm] at hw
    have hw' := Nat.eq_of_mul_eq_mul_left h.den hw
    exact gap.1 ((tight_at h c.chi t).mpr (by omega))
  · rintro ⟨ht,hw⟩ s hs
    rw [after_gap h c gap (ht.trans_le (hs.trans (Nat.le_add_right s d))),
      after_gap h c gap (ht.trans_le hs)]
    unfold roundUp
    rw [mul_add,← hw,add_right_comm,Nat.add_mul_div_left _ _ h.den]

end Rings
end FracDenom
