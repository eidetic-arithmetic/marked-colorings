/-
The odd cliques can require arbitrarily long paths before they
reach the cut bound. Even the two smallest cliques with triangles
have different intercepts.
-/
import FracDenom.StretchClique

namespace FracDenom.Stretch.Clique

variable {b i t : ℕ}

theorem top_line (hb : 0 < b) (t i : ℕ) :
    coeff (2*b+1) i * ((2*(b:ℝ)+1)*t/b) ≤ height (2*b+1) t i ↔
      0 ≤ ((b:ℝ)-i)*(((b:ℝ)-i)*t-b) := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : (0:ℝ) < b)]
  unfold coeff height
  push_cast
  have he : (0:ℝ) < 2*(2*(b:ℝ)+1) := by positivity
  rw [← mul_nonneg_iff_right_nonneg_of_pos he]
  constructor <;> intro <;> linarith

theorem onset_exact (hb : 0 < b) (ht : Odd t) :
    price (2*b+1) t = (2*(b:ℝ)+1)*t/b ↔ b ≤ t := by
  have hn : 3 ≤ 2*b+1 := by omega
  have test := necessary hn ht
  constructor
  · intro he
    by_cases hu : 1 < b
    · specialize test (b-1) (by omega) (by omega)
      rw [he,top_line hb,Nat.cast_sub hu.le,Nat.cast_one] at test
      have h : (b:ℝ) ≤ t := by linarith
      exact_mod_cast h
    have := ht.pos; omega
  intro h
  apply le_antisymm
  · have he : value (2*b+1) t b = (2*(b:ℝ)+1)*t/b := by
      unfold value coeff height
      push_cast
      rw [div_eq_div_iff (by have : (0:ℝ)<b := by positivity
                             exact (mul_pos (by positivity) (by linarith)).ne') (by positivity)]
      ring
    rw [← he]
    exact tests_iff.mp test b hb (by omega)
  apply (iff_bound hn ht).mpr
  intro i _ _
  rw [top_line hb]
  rcases le_or_gt b i with hl|hl
  · have hi : (b:ℝ)-i ≤ 0 := sub_nonpos.mpr (by exact_mod_cast hl)
    exact mul_nonneg_of_nonpos_of_nonpos hi
      (sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hi (by positivity)).trans (by positivity)))
  have hi : 1 ≤ (b:ℝ)-i := by
    have hh : (i:ℝ)+1 ≤ b := by exact_mod_cast hl
    linarith
  exact mul_nonneg (by linarith) (sub_nonneg.mpr
    ((show (b:ℝ) ≤ t by exact_mod_cast h).trans (le_mul_of_one_le_left (by positivity) hi)))

theorem three (ht : Odd t) : price 3 t = 3*t := by
  convert (onset_exact (show 0 < 1 by decide) ht).mpr ht.pos using 1
  norm_num

theorem four (ht : Odd t) : price 4 t = 3*t-1 := by
  have hn : 3 ≤ 4 := by decide
  apply le_antisymm
  · have hh := necessary hn ht 1 (by decide) (by decide)
    norm_num [coeff,height] at hh; linarith
  apply (iff_bound hn ht).mpr
  intro i hi hu
  rcases show i = 1 ∨ i = 2 by omega with rfl | rfl <;> norm_num [coeff,height] <;> linarith

end FracDenom.Stretch.Clique
