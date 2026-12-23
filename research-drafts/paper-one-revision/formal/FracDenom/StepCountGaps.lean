/-
Every eligible point in the span of the progression is on its line.
-/
import FracDenom.StepCountRun

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Direction.no_gap (h : Direction d a r j c) (hs : r*j < d)
    (ht : j*t+r*err d a t = d) (hp : 0 < t) (hu : Good d a s) (hl : t < s) :
    t+r ≤ s := by
  by_contra! he
  have hs' : 0 < d := by omega
  obtain ⟨k,hk,hv⟩ := h.bound hs' hu.pos
  have h₁ := Nat.mul_lt_mul_of_pos_left he h.drop
  rw [mul_add,mul_comm j r] at h₁
  have h₂ := Nat.mul_le_mul_left r (hu.record _ hp hl).le
  have hc : k = 1 := by
    by_contra! hn
    have := Nat.mul_le_mul_left d (show 2 ≤ k by omega)
    omega
  rw [hc,mul_one] at hv
  have hd : r ∣ s-t := by
    apply h.red.symm.dvd_of_dvd_mul_left
    have hg := Nat.dvd_sub (h.congr hs' hv) (h.congr hs' ht)
    rwa [Nat.add_sub_add_right,← Nat.mul_sub] at hg
  have := Nat.le_of_dvd (by omega : 0 < s-t) hd
  omega

theorem Run.core (h : Run d a r j c u m l) (hs : Good d a s) (hu : u ≤ s) (hl : s < u+m*r) :
    ∃ i < m, s = u+i*r := by
  let i := (s-u)/r
  have hr := h.up.trans h.under
  have hi : i < m := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
  have ht := Nat.div_mul_le_self (s-u) r
  have hh := Nat.lt_mul_div_succ (s-u) hr
  rw [Nat.mul_succ,mul_comm r] at hh
  refine ⟨i,hi,?_⟩
  have hs' : u+i*r ≤ s := by unfold i; omega
  rcases hs'.eq_or_lt with hv|hv
  · exact hv.symm
  have he : j*(u+i*r) + r*err d a (u+i*r) = d := by
    rw [(h.point hi.le).2,h.length]
    conv_rhs => rw [show m = m-i+i by omega]
    ring
  have hn := h.toDirection.no_gap h.short he (Nat.add_pos_left h.start _) hs hv
  unfold i at hn
  omega

theorem Run.classify (h : Run d a r j c u m l) (hs : Good d a s) :
    s < u ∨ (∃ i < m, s = u+i*r) ∨ err d a s ≤ l := by
  rcases lt_or_ge s u with hv|hv
  · exact Or.inl hv
  rcases lt_trichotomy s (u+m*r) with hl|hl|hl
  · exact Or.inr (Or.inl (h.core hs hv hl))
  · exact Or.inr (Or.inr (hl.symm ▸ h.tail.2.le))
  exact Or.inr (Or.inr ((hs.record _ h.tail.1.pos hl).le.trans h.tail.2.le))

end FracDenom.StepCount
