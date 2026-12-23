/-
The Walsh mechanism behind the compulsory event of mass `r^{-r}`.

Index the `r = 2^h` addresses by `Fin h → ZMod 2` and let
`W i j = (-1)^(i · j)`.  Character orthogonality gives `W * W = r • 1`.
Consequently the two linear systems
    y = W x,      W y = x ∘ next
force `x (next i) = r * x i`, so along any chain of `r` successive addresses the
first value is `r^{-r}` times the last.  (Paper: subsection "A compulsory event of
mass r^{-r}".)
-/
import FracDenom.Prelude

open Finset

namespace FracDenom.Walsh

variable {h : ℕ}

/-- Binary addresses of length `h`. -/
abbrev Addr (h : ℕ) := Fin h → ZMod 2

/-- The Walsh sign `(-1)^(i · j)`. -/
def W (i j : Addr h) : ℤ := (-1) ^ (∑ k, (i k * j k).val)

lemma neg_one_pow_val_add (a b : ZMod 2) :
    ((-1 : ℤ) ^ (a + b).val) = (-1) ^ a.val * (-1) ^ b.val := by
  fin_cases a <;> fin_cases b <;> decide

lemma W_eq_prod (i j : Addr h) : W i j = ∏ k, (-1 : ℤ) ^ (i k * j k).val := by
  unfold W; rw [Finset.prod_pow_eq_pow_sum]

lemma sum_sign (c : ZMod 2) : ∑ t : ZMod 2, (-1 : ℤ) ^ (c * t).val = if c = 0 then 2 else 0 := by
  fin_cases c <;> decide

/-- Character orthogonality: `∑ j, W i j * W j l = 2^h` if `i = l` and `0` otherwise. -/
theorem W_mul_W (i l : Addr h) :
    ∑ j, W i j * W j l = if i = l then (2 ^ h : ℤ) else 0 := by
  simp_rw [W_eq_prod, ← Finset.prod_mul_distrib]
  have hfac : ∀ (j : Addr h) (k : Fin h),
      (-1 : ℤ) ^ (i k * j k).val * (-1) ^ (j k * l k).val = (-1) ^ ((i k + l k) * j k).val := by
    intro j k
    rw [add_mul, neg_one_pow_val_add, mul_comm (l k) (j k)]
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun k t => (-1 : ℤ) ^ ((i k + l k) * t).val)]
  simp_rw [sum_sign]
  split_ifs with hil
  · subst hil
    simp [CharTwo.add_self_eq_zero]
  · obtain ⟨k, hk⟩ : ∃ k, i k ≠ l k := by
      by_contra hc; push Not at hc; exact hil (funext hc)
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [ite_eq_right]
    intro h0
    apply hk
    have : i k = -l k := eq_neg_of_add_eq_zero_left h0
    rw [this, ZModModule.neg_eq_self]

/-- Two applications of the Walsh system multiply by `r = 2^h`. -/
theorem walsh_double {x y z : Addr h → ℝ}
    (hy : ∀ i, y i = ∑ j, (W i j : ℝ) * x j) (hz : ∀ i, z i = ∑ j, (W i j : ℝ) * y j) :
    ∀ i, z i = 2 ^ h * x i := by
  intro i
  rw [hz]
  simp_rw [hy, Finset.mul_sum]
  rw [Finset.sum_comm]
  have : ∀ l, ∑ j, (W i j : ℝ) * ((W j l : ℝ) * x l) = (if i = l then (2 ^ h : ℝ) else 0) * x l := by
    intro l
    simp_rw [← mul_assoc, ← Finset.sum_mul]
    congr 1
    have := W_mul_W i l
    have h' : ((∑ j, W i j * W j l : ℤ) : ℝ) = ((if i = l then (2 ^ h : ℤ) else 0 : ℤ) : ℝ) := by
      rw [this]
    push_cast at h'
    rw [← h']
  simp_rw [this]
  simp

/-- Along a chain `next` of addresses, `y = W x` and `W y = x ∘ next` force geometric
growth with ratio `r = 2^h`; iterating `n` times multiplies by `r^n`. -/
theorem walsh_chain {x y : Addr h → ℝ} (next : Addr h → Addr h)
    (hy : ∀ i, y i = ∑ j, (W i j : ℝ) * x j)
    (hz : ∀ i, x (next i) = ∑ j, (W i j : ℝ) * y j) (i : Addr h) (n : ℕ) :
    x (next^[n] i) = (2 ^ h) ^ n * x i := by
  have step := walsh_double (z := fun i => x (next i)) hy hz
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', step, ih, pow_succ]; ring

end FracDenom.Walsh
