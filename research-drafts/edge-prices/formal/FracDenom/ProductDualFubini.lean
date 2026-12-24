/-
Summing the vertex weights of the product in either order.
-/
import FracDenom.ProductDualProduct

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable {S T : V × W → Prop} {U : V → Prop} {z : W → ℝ}

variable [Fintype V] [Fintype W]


def tensor (w : V → ℝ) (z : W → ℝ) (u : V × W) : ℝ := w u.1 * z u.2

omit [Fintype V] [Fintype W] in
theorem tensor_pos (p : Weight G w) (q : Weight H z) (v : V × W) :
    0 ≤ tensor w z v := mul_nonneg (p.nonneg _) (q.nonneg _)

theorem total (w : V → ℝ) (z : W → ℝ) :
    ∑ v, tensor w z v = (∑ i, w i) * ∑ j, z j := by
  simp only [Fintype.sum_prod_type,tensor,mul_sum,sum_mul]
  rw [sum_comm]

lemma by_row (w : V → ℝ) (z : W → ℝ) (S : V × W → Prop) :
    mass (tensor w z) S = ∑ i, w i * mass z (row S i) := by
  simp only [mass,Fintype.sum_prod_type,tensor,mul_sum,mul_ite,mul_zero]
  rfl

lemma by_col (w : V → ℝ) (z : W → ℝ) (S : V × W → Prop) :
    mass (tensor w z) S = ∑ j, z j * mass w (col S j) := by
  simp only [mass,Fintype.sum_prod_type,tensor,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [mul_comm]
  rfl

theorem covered (h : Free (product G H) S) (p : Weight G w) (q : Weight H z) :
    mass (tensor w z) S + mass (tensor w z) (across G S) +
      mass (tensor w z) (along G H S) ≤ (∑ i, w i) * ∑ j, z j := by
  rw [← union (fun _ => no_across),← union (fun _ e => e.elim (no_along h) (separate h)),
    ← total]
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  exact tensor_pos p q i

theorem partition (G : SimpleGraph V) (S : V × W → Prop) (m : V × W → ℝ) :
    mass m (solo G S) + mass m (twice G S) = mass m S := by
  rw [← union (fun _ p q => p.2 q.2)]
  congr 1
  funext i
  simp only [solo,twice]
  apply propext
  tauto

end FracDenom.ProductDual
