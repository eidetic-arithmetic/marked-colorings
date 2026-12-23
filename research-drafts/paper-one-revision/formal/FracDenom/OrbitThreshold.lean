/-
Extracting the least positive solution and applying projection, with the pentagon at the lower endpoint of the numerator range.
-/
import FracDenom.OrbitPrices

open Finset SimpleGraph
namespace FracDenom.Orbit

open Rings Swing Interpolation
variable {q h n t m s a r k L : ℕ} {E : Finset ℕ} {f : ℕ → ℕ}


theorem smaller_pair (hq : 2*h < q) (hh : 2 ≤ h) (hv : h*n = q*t+1) :
    ∃ m r, h*r = q*m+1 ∧ r < q ∧ Ratio r m := by
  have hd : 0 < h := by omega
  let m := t%h
  let a := t/h
  have hl : m < h := Nat.mod_lt _ hd
  have he : h*a+m = t := Nat.div_add_mod _ _
  have hu : h*(q*a)+(q*m+1) = h*n := by rw [hv,← he]; ring
  let r := n-q*a
  have hr : h*r = q*m+1 := by rw [show r = n-q*a from rfl,Nat.mul_sub]; omega
  have ht : r < q := by
    have hc := Nat.mul_le_mul_left q hl
    rw [Nat.mul_succ,mul_comm q h] at hc
    exact lt_of_mul_lt_mul_left (by omega : h*r < h*q) hd.le
  have hm : 0 < m := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero,zero_add] at hr
    exact (show h ≠ 1 by omega) (Nat.eq_one_of_mul_eq_one_right hr)
  refine ⟨m,r,hr,ht,hm,?_,Farey.coprime (show r*h = q*m+1 by rw [mul_comm,hr])⟩
  apply lt_of_mul_lt_mul_left _ hd.le
  rw [← mul_assoc,mul_comm h 2,hr]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hq.le)

theorem threshold (hq : 2*h < q) (hh : 2 ≤ h) (hv : h*n = q*t+1) :
    (q = 5 ∧ h = 2) ∨ ∃ p : Band, p.q = q ∧ p.h = h := by
  have hc := CeilingTests.reduced (show n*h = q*t+1 by rw [mul_comm,hv])
  by_cases he : 7 ≤ q
  · obtain ⟨m,r,hr,ht,hd⟩ := smaller_pair hq hh hv
    exact Or.inr ⟨⟨q,h,r,m,he,hh,⟨by omega,hq,hc⟩,hd,ht,hr⟩,rfl,rfl⟩
  have : h = 2 := by omega
  subst h
  have he' : q ≠ 6 := by rintro rfl; revert hc; decide
  exact Or.inl ⟨by omega,rfl⟩

theorem implication (hq : 2*h < q) (hh : 2 ≤ h) {H : Finset (ℕ × ℕ)}
    (hs : ∀ z ∈ H, q*z.1 < h*z.2) (hv : h*n = q*t+1) : Pentagon.Entails H t n ↔ (t,n) ∈ H := by
  rcases threshold hq hh hv with ⟨rfl,rfl⟩|⟨p,rfl,rfl⟩
  · exact Pentagon.implication hs hv
  exact independent_bounds hs hv

end FracDenom.Orbit
