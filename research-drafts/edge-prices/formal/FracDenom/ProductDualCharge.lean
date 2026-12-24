/-
The cost of the two disjoint sets of missing entries.
-/
import FracDenom.ProductDualFubini

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable {S T : V × W → Prop} {U : V → Prop} {z : W → ℝ}

variable [Fintype V] [Fintype W]

variable [DecidableEq V] [DecidableEq W]


omit [DecidableEq W] in
lemma across_cost (p : Optimal G w) (q : Weight H z) (S : V × W → Prop) :
    (fracChromaticNumber G-1)*mass (tensor w z) (solo G S) ≤
      mass (tensor w z) (across G S) := by
  rw [by_col,by_col,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (expansion p (solo_free G S j)) (q.nonneg j)

omit [DecidableEq V] in
lemma along_cost (p : Weight G w) (q : Optimal H z) (h : Free (product G H) S) :
    (fracChromaticNumber H-1)*mass (tensor w z) (twice G S) ≤
      mass (tensor w z) (along G H S) := by
  rw [by_row,by_row,mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (expansion q (twice_free h i)) (p.nonneg i)

theorem charge (p : Optimal G w) (q : Optimal H z) (h : Free (product G H) S) :
    fracChromaticNumber G * mass (tensor w z) (solo G S) +
      fracChromaticNumber H * mass (tensor w z) (twice G S) ≤
        fracChromaticNumber G * fracChromaticNumber H := by
  have a := covered h p.toWeight q.toWeight
  rw [p.value,q.value,← partition G S] at a
  linarith [across_cost p q.toWeight S,along_cost p.toWeight q h]

theorem restricted (p : Optimal G w) (q : Optimal H z) (h : Free (product G H) S)
    (a : fracChromaticNumber H ≤ fracChromaticNumber G) (b : 0 < fracChromaticNumber H)
    (l : ∀ i j, U i → solo G S (i,j)) :
    (fracChromaticNumber G - fracChromaticNumber H)*mass w U +
      mass (tensor w z) S ≤ fracChromaticNumber G := by
  have t : fracChromaticNumber H * mass w U ≤ mass (tensor w z) (solo G S) := by
    rw [by_col,← q.value,sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (mono p.nonneg (fun i => l i j)) (q.nonneg j)
  have g := mul_le_mul_of_nonneg_left t (sub_nonneg.mpr a)
  rw [← partition G S]
  apply le_of_mul_le_mul_left _ b
  linarith only [g,charge p q h]

end FracDenom.ProductDual
