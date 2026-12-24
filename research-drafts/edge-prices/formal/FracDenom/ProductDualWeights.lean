/-
Fractional graph values admit optimal vertex weights, including on the empty graph.
-/
import FracDenom.ProductDualMass
import FracDenom.FirstFold

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable [Fintype V] [DecidableEq V]


structure Weight (G : SimpleGraph V) (w : V → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  bound : ∀ A : Finset V, G.IsIndepSet (A : Set V) → ∑ i ∈ A, w i ≤ 1

structure Optimal (G : SimpleGraph V) (w : V → ℝ) : Prop extends Weight G w where
  value : ∑ i, w i = fracChromaticNumber G

theorem exists_weights (G : SimpleGraph V) : ∃ w, Optimal G w := by
  obtain ⟨u,p⟩ := exists_optimal G
  have b : 0 ≤ fracChromaticNumber G := p ▸ u.weight_nonneg
  rcases b.eq_or_lt with e|e
  · exact ⟨fun _ => 0,⟨⟨by simp,by simp⟩,by simp [← e]⟩⟩
  obtain ⟨f,h⟩ := sep G e
  refine ⟨prices _ f,⟨⟨?_,?_⟩,h.total⟩⟩
  · intro v
    exact div_nonneg (mul_nonneg b (h.mono (by intro i; unfold mark; split <;> norm_num)))
      h.positive.le
  intro A i
  rw [prices_sum,div_le_iff₀ h.positive,one_mul]
  exact h.unit i

lemma sign_value (G : SimpleGraph V) : 0 ≤ fracChromaticNumber G := by
  obtain ⟨w,p⟩ := exists_weights G
  rw [← p.value]
  exact sum_nonneg fun i _ => p.nonneg i

end FracDenom.ProductDual
