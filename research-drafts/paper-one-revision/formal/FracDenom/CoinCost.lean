/-
Count occupied residue classes. Once the number of possible
classes exceeds the number of generators, charge each generator
at most once at each remaining level.
-/
import FracDenom.CoinQuotient

namespace FracDenom.Coins
open Finset

def work (h r : ℕ) := ∑ j ∈ range h, min (2^j) r

theorem step {l r t : ℕ} (e : l+r ≤ t) (f : 0 < t) (h : ℕ) :
    work h l + work h r + 1 ≤ work (h+1) t := by
  unfold work
  rw [sum_range_succ' (fun j => min (2^j) t), ← sum_add_distrib]
  refine Nat.add_le_add (sum_le_sum ?_) (by simp; omega)
  intro j _
  rw [pow_succ]
  omega

theorem full (h r : ℕ) : work h r + 1 ≤ 2^h := by
  induction h with
  | zero => simp [work]
  | succ h ih =>
    unfold work at *
    rw [sum_range_succ,pow_succ]
    omega

theorem split_at (h r i : ℕ) : work h r + 1 ≤ 2^i + r*(h-i) := by
  induction h with
  | zero =>
    have := Nat.two_pow_pos i
    simp [work]; omega
  | succ h ih =>
    by_cases g : h < i
    · exact (full _ _).trans ((Nat.pow_le_pow_right (by decide : 0 < 2) g).trans
        (Nat.le_add_right _ _))
    rw [show h+1-i = h-i+1 by omega,mul_add,mul_one]
    unfold work at *
    rw [sum_range_succ]
    omega

theorem sparse (h r : ℕ) (e : 0 < r) :
    work h r + 1 ≤ r*(1+(h-Nat.log 2 r)) := by
  apply (split_at h r (Nat.log 2 r)).trans
  rw [mul_add r 1,mul_one]
  exact Nat.add_le_add_right (Nat.pow_log_le_self _ e.ne') _

theorem test {h : ℕ} {T : Finset ℕ} (e : ∀ p ∈ T, 0 < p ∧ p < 2^h) :
    Checks (sums T) (1+1255*work h #T) := by
  induction h generalizing T with
  | zero =>
    have u : T = ∅ := eq_empty_of_forall_notMem fun p g => by
      have := e p g
      simp at this
      omega
    rw [u]
    simpa [sums,work] using zero
  | succ h ih =>
    rcases T.eq_empty_or_nonempty with u|u
    · rw [u]
      simpa [sums,work] using zero
    have f (b : ℕ) := ih (T := branch T b) fun _ =>
      branch_bound (fun p g => (e p g).2)
    rw [quotient (fun p g => (e p g).1)]
    apply (((root_test T).join (f 0).dup).join (f 1).odd).grow
    have := step (branch_card T) (card_pos.mpr u) h
    omega

end FracDenom.Coins
