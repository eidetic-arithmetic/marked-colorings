/-
The entire ceiling below the new denominator is unchanged.
Buy a special block when the remainder would hit the peak.
-/
import FracDenom.WindowsProtect
import FracDenom.FareyFive

open SimpleGraph Finset
namespace FracDenom.Windows
open Rings Splice Swing Interpolation

variable {p k n t s : ℕ} {f : ℕ → ℕ}

theorem compare {m a : ℕ} (hk : 0 < k) (ha : 0 < a) (h : p*a ≤ m*k) (s : ℕ) :
    roundUp p k s ≤ roundUp m a s := by
  apply (rounded hk).mpr
  apply Nat.le_of_mul_le_mul_right _ ha
  rw [mul_right_comm p,show k*roundUp m a s*a = k*(a*roundUp m a s) by ring]
  exact (Nat.mul_le_mul_right s h).trans (by
    rw [mul_comm m,mul_assoc]; exact Nat.mul_le_mul_left _ ((rounded ha).mp le_rfl))

theorem same (d : Stars.Pair p k n t) (hs : s < k) :
    roundUp p k s = roundUp n t s := by
  refine (compare d.large.den d.small.den (by have := d.gap; omega) s).antisymm ?_
  apply (rounded d.small.den).mpr
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_right (a := k)
  rw [mul_right_comm n,d.gap,add_mul,one_mul,Nat.succ_mul]
  have h := Nat.mul_le_mul_right t ((rounded d.large.den).mp (le_refl (roundUp p k s)))
  rw [mul_right_comm p,show k*roundUp p k s*t = t*roundUp p k s*k by ring] at h
  omega

theorem at_fold (d : Stars.Pair p k n t) (ht : t < k) :
    roundUp p k t = n := by
  rw [same d ht]
  simpa using rounded_mul d.small.den n 1

theorem off (d : Stars.Pair p k n t) (ht : t < k)
    (hf : Price f) (hl : f ≤ Farey.cost n t) (hk : f k ≤ p)
    (hb : f (k+t) ≤ p+n) (s : ℕ) (hs : s ≠ t) : f s ≤ roundUp p k s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases he : s < k
    · rw [same d he]
      simpa [Farey.cost,hs] using hl s
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt he)
    have hu : u < k+u := by have := d.large.den; omega
    have hr : roundUp p k (k+u) = p+roundUp p k u := by
      simpa using rounded_add d.large.den p 1 u
    rw [hr]
    by_cases hx : u = t
    · rw [hx,at_fold d ht]
      exact hb
    exact (hf.subadd _ _).trans (Nat.add_le_add hk (ih u hu hx))

theorem test (d : Stars.Pair p k n t) (ht : t < k) :
    Price (bump (roundUp p k) t) := by
  obtain ⟨f,hf,hl,he,hk,hb⟩ := stay d
  have h := (Price.circle d.large).maximum hf
  have eq : (fun s => max (roundUp p k s) (f s)) = bump (roundUp p k) t := by
    funext s
    by_cases hs : s = t
    · simp [bump,hs,he,at_fold d ht]
    simp [bump,hs,max_eq_left (off d ht hf hl hk hb s hs)]
  rwa [eq] at h

end FracDenom.Windows
