/- Fixed-length base-r prefixes, including leading zeros. -/
import FracDenom.Count

open Finset
namespace FracDenom.Count

def digitPrefix (r k l j : ℕ) : ℕ := k / r ^ (l-j)
def digit (r k l j : ℕ) : ℕ := digitPrefix r k l (j+1) % r

lemma prefix_zero {r k l : ℕ} (hk : k < r ^ l) : digitPrefix r k l 0 = 0 := by
  simp [digitPrefix,Nat.div_eq_of_lt hk]

lemma prefix_last (r k l : ℕ) : digitPrefix r k l l = k := by simp [digitPrefix]

lemma prefix_step {r k l j : ℕ} (hj : j < l) :
    digitPrefix r k l (j+1) = r * digitPrefix r k l j + digit r k l j := by
  have hpow : r ^ (l-j) = r ^ (l-(j+1)) * r := by
    rw [← pow_succ]; congr 1; omega
  unfold digit digitPrefix
  rw [hpow,← Nat.div_div_eq_div_mul]
  have h := Nat.mod_add_div (k / r ^ (l-(j+1))) r
  omega

lemma digit_lt {r k l j : ℕ} (hr : 0 < r) : digit r k l j < r :=
  Nat.mod_lt _ hr

theorem prefix_sound {r k l : ℕ} (hk : k < r ^ l)
    (u : ℝ) (x : ℕ → ℝ) (h0 : x 0 = 0)
    (hs : ∀ j < l, x (j+1) = r * x j + digit r k l j * u) :
    x l = k * u := by
  have h : ∀ j ≤ l, x j = digitPrefix r k l j * u := by
    intro j hj
    induction j with
    | zero => rw [h0,prefix_zero hk]; simp
    | succ j ih =>
      rw [hs j (by omega),ih (by omega),prefix_step (by omega : j < l)]
      push_cast
      ring
  simpa [prefix_last] using h l le_rfl

lemma prefix_le (r k l j : ℕ) : digitPrefix r k l j ≤ k := Nat.div_le_self _ _

lemma digit_le (r k l j : ℕ) : digit r k l j ≤ k :=
  (Nat.mod_le _ _).trans (prefix_le _ _ _ _)

theorem prefix_sum_bound {r k l : ℕ} (hr : 2 ≤ r) (hl : 2 ≤ l) :
    r * (r-1) * (∑ j ∈ Finset.range (l-1), digitPrefix r k l j) ≤ k := by
  have htel : ∀ n ≤ l, (r-1) * (∑ j ∈ Finset.range n, digitPrefix r k l j) ≤ digitPrefix r k l n := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.mul_add]
      have hp := prefix_step (r := r) (k := k) (l := l) (j := n) (by omega)
      have he : (r-1) * digitPrefix r k l n + digitPrefix r k l n = r * digitPrefix r k l n := by
        rw [← Nat.succ_mul]; congr 1; omega
      omega
  have h1 := htel (l-1) (by omega)
  have h2 := Nat.mul_le_mul_left r h1
  have hp := prefix_step (r := r) (k := k) (l := l) (j := l-1) (by omega)
  rw [show l-1+1 = l by omega,prefix_last] at hp
  rw [Nat.mul_assoc]
  exact h2.trans (by omega)

end FracDenom.Count
