/-
The ratio test of linear programming, stated once.

Finitely many affine functions `t ↦ a r + t * b r` are nonnegative at `t = 0`.  A row is
*tight* when `a r = 0`.  If every tight row is constant (`b r = 0`) and some row decreases
(`b r < 0`), then moving to the first `t > 0` at which a decreasing row reaches zero keeps
every row nonnegative and makes strictly more rows tight (`ratio_test`).

Both uses in this library are instances:
* `Rational.exists_better_aux`: the rows are the weights `w I ≥ 0` and the coverages
  `cov w v - 1 ≥ 0` of a fractional coloring, and "non-tight rows" is the potential
  `|support| + |non-tight vertices|`;
* `Poly.ratio`: the rows are the slacks `c r - (A x)_r ≥ 0` of a polytope.
-/
import FracDenom.Prelude

open Finset

namespace FracDenom

variable {R : Type*} [Fintype R]

/-- The rows not tight at `t`. -/
noncomputable def loose (a b : R → ℝ) (t : ℝ) : Finset R :=
  univ.filter fun r => a r + t * b r ≠ 0

/-- **Ratio test.** -/
lemma ratio_test (a b : R → ℝ) (ha : ∀ r, 0 ≤ a r) (htight : ∀ r, a r = 0 → b r = 0)
    (hdec : ∃ r, b r < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ r, 0 ≤ a r + t * b r) ∧ (loose a b t).card < (loose a b 0).card := by
  classical
  let Neg := univ.filter fun r => b r < 0
  have hN : Neg.Nonempty := by
    obtain ⟨r, hr⟩ := hdec; exact ⟨r, by simp [Neg, hr]⟩
  obtain ⟨r₀, hr₀, hmin⟩ := Neg.exists_min_image (fun r => a r / (-b r)) hN
  have hb₀ : b r₀ < 0 := (Finset.mem_filter.1 hr₀).2
  have ha₀ : 0 < a r₀ := by
    rcases (ha r₀).lt_or_eq with h | h
    · exact h
    · exact absurd (htight r₀ h.symm) hb₀.ne
  set t := a r₀ / (-b r₀) with ht
  have htpos : 0 < t := div_pos ha₀ (by linarith)
  have hr₀t : a r₀ + t * b r₀ = 0 := by
    rw [ht, div_mul_eq_mul_div, mul_comm, ← neg_neg (b r₀ * a r₀), neg_div_neg_eq _ _]
    field_simp [hb₀.ne]; ring
  refine ⟨t, htpos, fun r => ?_, ?_⟩
  · by_cases hr : b r < 0
    · have h : t ≤ a r / (-b r) := hmin r (by simp [Neg, hr])
      have := (le_div_iff₀ (neg_pos.2 hr)).1 h
      linarith
    · push Not at hr
      exact add_nonneg (ha r) (mul_nonneg htpos.le hr)
  · apply Finset.card_lt_card
    refine ⟨fun r hr => ?_, fun hsub => ?_⟩
    · simp only [loose, Finset.mem_filter, Finset.mem_univ, true_and, zero_mul,
        add_zero] at hr ⊢
      intro h0; apply hr; rw [htight r h0, h0]; ring
    · have : r₀ ∈ loose a b 0 := by simp [loose, ha₀.ne']
      have := hsub this
      simp only [loose, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this hr₀t

end FracDenom
