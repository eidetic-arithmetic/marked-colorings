/-
A rounded subcombination fits both a requested vector and
its complement. Whatever remains fits in a bounded number of
blocks, even if the original point had very large degree.
-/
import FracDenom.DiagramAction
import FracDenom.PairSets

open Finset SimpleGraph
namespace FracDenom.Tray
variable {R : Type} [Fintype R] {t : R → ℝ} {u s B : ℕ}

noncomputable def retain (u : ℕ) (t : R → ℝ) (r : R) : ℕ := ⌊t r⌋₊ - u

omit [Fintype R] in
lemma retain_le (ht : ∀ r, 0 ≤ t r) (u : ℕ) (r : R) : (retain u t r : ℝ) ≤ t r :=
  (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (ht r))

omit [Fintype R] in
lemma retain_drop (ht : ∀ r, 0 ≤ t r) (r : R) (hr : retain u t r ≠ 0) :
    (retain u t r : ℝ) + u ≤ t r := by
  rw [← Nat.cast_add,retain,Nat.sub_add_cancel (by unfold retain at hr; omega)]
  exact Nat.floor_le (ht r)

theorem fits (ht : ∀ r, 0 ≤ t r) (f : R → ℕ)
    (he : ∑ r, t r * (f r:ℝ) ≤ (s:ℝ)+u) :
    ∑ r, retain u t r * f r ≤ s := by
  classical
  by_cases h : ∀ r, retain u t r * f r = 0
  · simp [h]
  push Not at h
  obtain ⟨r,hr⟩ := h
  have h1 : retain u t r ≠ 0 := left_ne_zero_of_mul hr
  have h2 : (1:ℝ) ≤ f r := by exact_mod_cast Nat.pos_of_ne_zero (right_ne_zero_of_mul hr)
  let g (a) := (t a - retain u t a) * (f a:ℝ)
  have hg (a) (_ : a ∈ univ) : 0 ≤ g a :=
    mul_nonneg (sub_nonneg.mpr (retain_le ht _ _)) (by positivity)
  have hh : (u:ℝ) ≤ g r := le_trans (by linarith [retain_drop ht r h1] :
    (u:ℝ) ≤ t r - retain u t r) (le_mul_of_one_le_right
      (sub_nonneg.mpr (retain_le ht _ _)) h2)
  have hx := hh.trans (single_le_sum hg (mem_univ _))
  simp only [g,sub_mul,sum_sub_distrib] at hx
  exact_mod_cast (show (∑ a, (retain u t a:ℝ) * (f a:ℝ)) ≤ s by linarith)

theorem leftover (ht : ∀ r, 0 ≤ t r) (u : ℕ) (f : R → ℕ)
    (hb : ∀ r, f r ≤ B) (he : ∑ r, t r * (f r:ℝ) = (s:ℝ)) :
    (∑ r, retain u t r * f r) ≤ s ∧
      s ≤ (∑ r, retain u t r * f r) + Fintype.card R*B*(1+u) := by
  refine ⟨fits ht f (by rw [he]; simp),?_⟩
  have hi (r) : t r ≤ (retain u t r:ℝ) + (1+u) := by
    have hl : (⌊t r⌋₊:ℝ) ≤ (retain u t r:ℝ)+u := by
      exact_mod_cast (show ⌊t r⌋₊ ≤ retain u t r+u by unfold retain; omega)
    linarith [Nat.lt_floor_add_one (t r)]
  have hx : ∀ r ∈ univ, t r * (f r:ℝ) ≤
      (retain u t r:ℝ) * f r + (B:ℝ)*(1+u) := by
    intro r _
    calc
      _ ≤ ((retain u t r:ℝ)+(1+u))*f r := mul_le_mul_of_nonneg_right (hi r) (by positivity)
      _ ≤ _ := by
        rw [add_mul,mul_comm (1+(u:ℝ))]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hb r))
          (by positivity)) _
  have hy := sum_le_sum hx
  rw [he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_assoc] at hy
  exact_mod_cast hy

end FracDenom.Tray
