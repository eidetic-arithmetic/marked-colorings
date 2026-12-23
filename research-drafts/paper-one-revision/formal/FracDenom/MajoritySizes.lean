/-
The largest zero set accounts for every unassigned name. The other two are singletons.
-/
import FracDenom.MajorityCorner

open Finset SimpleGraph
namespace FracDenom.Majority


theorem limits {x y z m : ℕ} (hy : 1 ≤ y) (hz : 1 ≤ z) (ha : y ≤ x) (hb : z ≤ x)
    (h₁ : x*y ≤ m) (h₂ : z*x ≤ m) (h₀ : m+2 ≤ x+y+z)
    (hn : x*y = m → y*z = m → z*x = m → False) :
    2 ≤ x ∧ y = 1 ∧ z = 1 ∧ x = m := by
  have hx : 2 ≤ x := by
    by_contra! hx
    have i : x=1 := by omega
    have j : y=1 := by omega
    have k : z=1 := by omega
    rw [i,j] at h₁
    have hm : m = 1 := by omega
    exact hn (by rw [i,j,hm]) (by rw [j,k,hm]) (by rw [i,k,hm])
  have hg : y = 1 ∧ z = 1 := by
    by_contra! h
    have hx' : 2*x ≤ m := by
      rcases le_or_gt 2 y with g|g
      · exact (Nat.mul_le_mul_right x g).trans (by rw [mul_comm]; exact h₁)
      exact (Nat.mul_le_mul_right x (show 2 ≤ z by omega)).trans h₂
    have uy : y ≤ 2 := by
      by_contra! k
      have := Nat.mul_le_mul_left x (show 3 ≤ y from k)
      omega
    have uz : z ≤ 2 := by
      by_contra! k
      have := Nat.mul_le_mul_right x (show 3 ≤ z from k)
      omega
    have he : x = 2 ∧ y = 2 ∧ z = 2 ∧ m = 4 := by omega
    obtain ⟨e,f,g,j⟩ := he
    subst x y z m
    exact hn rfl rfl rfl
  obtain ⟨e,f⟩ := hg
  subst y z
  omega

end FracDenom.Majority
