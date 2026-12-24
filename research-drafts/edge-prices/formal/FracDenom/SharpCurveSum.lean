/-
Summing a marked union and the weights of all the row lists.
-/
import FracDenom.SharpCurveCertificate

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}


variable [Fintype Ω] [DecidableEq Ω]

lemma sum_bits (A : Finset Ω) : ∑ o : Ω, bit (o ∈ A) = (#A : ℝ) := by
  have h : (fun o => bit (o ∈ A)) = (fun o => if o ∈ A then (1:ℝ) else 0) := by
    funext o
    by_cases t : o ∈ A <;> simp [bit,t]
  rw [h,← sum_filter]
  simp

lemma sum_union (A B : Finset Ω) :
    ∑ o : Ω, bit (o ∈ A ∨ o ∈ B) = (#(A ∪ B) : ℝ) := by
  simpa only [mem_union] using sum_bits (A ∪ B)

lemma sum_lists [Fintype V] (w : V → ℝ) (L : V → Finset Ω) (h : ∀ i, #(L i) = s) :
    ∑ o : Ω, mass w (fun i => o ∈ L i) = (∑ i, w i) * s := by
  rw [ProductDual.count]
  simp only [inter_univ,h,sum_mul]

end FracDenom.SharpCurve
