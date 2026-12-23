/-
A whole modular progression strictly inside one semicircle
has step zero. Here the endpoints are both excluded.
-/
import FracDenom.CircleArc

namespace FracDenom.Swing

def Inside (p x : ℕ) := 0 < x ∧ 2*x < p

def Pass (p r u : ℕ) := Inside p (u*r%p)

def Tests (p r s : ℕ) := ∀ u, Pass p r u → Pass p s u

variable {p r s u v k : ℕ}

theorem cancel_step (f : ℕ → ℕ) (h : ∀ n, Inside p (f n))
    (eq : ∀ n, f (n+1) = (f n + k)%p) (hk : k < p) : k = 0 := by
  have hu (n : ℕ) : f n < p := by have := (h n).2; omega
  by_cases he : 2*k ≤ p
  · have heq (n : ℕ) : f n = f 0 + n*k := by
      induction n with
      | zero => simp
      | succ n ih =>
        have hn := (h n).2
        rw [eq,Nat.mod_eq_of_lt (by omega),ih,Nat.succ_mul,add_assoc]
    by_contra hn
    have ht := Nat.mul_le_mul_left p (show 1 ≤ k by omega)
    rw [mul_one] at ht
    have := heq p
    have := hu p
    omega
  · have hl (n : ℕ) : f (n+1) < f n := by
      have ha := (h (n+1)).2
      rw [eq] at ha ⊢
      by_cases ht : f n + k < p
      · rw [Nat.mod_eq_of_lt ht] at ha
        omega
      · have := hu n
        rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
        omega
    have hb (n : ℕ) : f n + n ≤ f 0 := by
      induction n with
      | zero => simp
      | succ n ih => have := hl n; omega
    have := hu 0
    have := hb p
    omega

theorem shifted (p s u v n : ℕ) :
    ((u+(n+1)*v)*s)%p = (((u+n*v)*s)%p + (v*s)%p)%p := by
  rw [← Nat.add_mod,show (u+(n+1)*v)*s = (u+n*v)*s + v*s by ring]

theorem Tests.kernel (h : Tests p r s) (hp : 0 < p) (hu : Pass p r u)
    (hv : v*r%p = 0) : v*s%p = 0 := by
  have he (n : ℕ) : (u+n*v)*r%p = u*r%p := by
    induction n with
    | zero => simp
    | succ n ih => rw [shifted,ih,hv,add_zero,Nat.mod_mod]
  exact cancel_step (fun n => (u+n*v)*s%p)
    (fun n => h _ (by unfold Pass; rw [he]; exact hu)) (shifted p s u v) (Nat.mod_lt _ hp)

end FracDenom.Swing
