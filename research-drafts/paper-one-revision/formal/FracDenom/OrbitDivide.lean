/-
Splitting a strict budget at the first excess-one palette.
-/
import FracDenom.OrbitBelow

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}


theorem fold_pos (p : Band) (a : ℕ) : 0 < fold p a := Nat.add_pos_left p.right.den _

theorem fold_large (p : Band) (a : ℕ) : a ≤ fold p a :=
  (Nat.le_mul_of_pos_left a p.left.den).trans (Nat.le_add_left _ _)

theorem budget_fold (p : Band) (a : ℕ) : budget p (fold p a) = size p a := by
  apply le_antisymm (fits.mpr (by rw [excess]; omega))
  apply Nat.le_of_mul_le_mul_left _ p.left.den
  rw [excess]
  exact tight p _

theorem unit_excess (e : p.h*n = p.q*s+1) : ∃ a, s = fold p a ∧ n = size p a := by
  have hd (x y a b : ℕ) (hx : p.h*x = p.q*a+1) (hy : p.h*y = p.q*b+1) : p.h ∣ a-b := by
    apply p.left.reduced.symm.dvd_of_dvd_mul_left
    exact ⟨x-y,by rw [Nat.mul_sub,Nat.mul_sub,hx,hy]; omega⟩
  have hl : p.m ≤ s := by
    by_contra! hs
    have hv := Nat.le_of_dvd (by omega : 0 < p.m-s) (hd _ _ _ _ p.gap e)
    have := p.lt
    omega
  obtain ⟨a,ha⟩ := hd _ _ _ _ e p.gap
  have ht : s = fold p a := by unfold fold; omega
  refine ⟨a,ht,Nat.eq_of_mul_eq_mul_left p.left.den ?_⟩
  rw [excess,e,ht]

theorem remainder (hn : p.q*s < p.h*n) (he : ∀ a, s ≠ fold p a) (hs : p.m ≤ s) :
    p.m < s ∧ p.n ≤ n ∧ p.q*(s-p.m) < p.h*(n-p.n) := by
  have hv : p.q*s+1 < p.h*n := by
    by_contra! h
    obtain ⟨a,hf,-⟩ := unit_excess (p := p) (s := s) (n := n) (by omega)
    exact he _ hf
  have hu : s ≠ p.m := by simpa only [fold,mul_zero,add_zero] using he 0
  have hl := Nat.mul_le_mul_left p.q hs
  have hh : p.n ≤ n := Nat.le_of_mul_le_mul_left
    (by rw [p.gap]; omega : p.h*p.n ≤ p.h*n) p.left.den
  rw [Nat.mul_sub,Nat.mul_sub,p.gap]
  omega

end FracDenom.Orbit
