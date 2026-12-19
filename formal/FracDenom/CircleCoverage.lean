/-
At weight p/k a homomorphic image of the p-circle has no excess
coverage, even when other vertices in the graph may have excess.
-/
import FracDenom.CircleGraph
import FracDenom.Cleared

open Finset SimpleGraph
namespace FracDenom.Rings

variable {V : Type} [Fintype V] [DecidableEq V] {p k : ℕ} [NeZero p] (h : Ratio p k)

include h

theorem tight_image {G : SimpleGraph V} (a : circle p k →g G)
    (f : FracColoring G) (hf : f.weight = (p:ℝ)/k) (x : ZMod p) :
    f.TightAt (a x) := by
  let C (i : ZMod p) := ∑ J ∈ univ.filter (fun J : Finset V => a i ∈ J), f.w J
  have hc (i) : 1 ≤ C i := f.cover _
  have bound (J : Finset V) : ∑ i, (if a i ∈ J then f.w J else 0) ≤ k*f.w J := by
    by_cases e : G.IsIndepSet (J : Set V)
    · have he : (circle p k).IsIndepSet
          (↑(univ.filter (fun i => a i ∈ J)) : Set (ZMod p)) := by
        intro i hi j hj _ hd
        exact e (mem_filter.mp hi).2 (mem_filter.mp hj).2 (a.map_adj hd).ne (a.map_adj hd)
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast indep_bound h he) (f.nonneg _)
    · simp [f.indep _ e]
  have total : ∑ i, C i ≤ ∑ _ : ZMod p, (1:ℝ) := by
    simp only [C,Finset.sum_filter]
    rw [sum_comm]
    apply (sum_le_sum (fun J _ => bound J)).trans
    rw [← Finset.mul_sum,show ∑ J, f.w J = (p:ℝ)/k from hf,
      mul_div_cancel₀ _ (by exact_mod_cast h.den.ne')]
    simp [ZMod.card]
  exact ((sum_eq_sum_iff_of_le (s := univ) (fun i _ => hc i)).mp
    (le_antisymm (sum_le_sum fun i _ => hc i) total) x (mem_univ _)).symm

theorem tight_all {F : SimpleGraph V} (f : FracColoring (graph p k F))
    (hf : f.weight = (p:ℝ)/k) (v : Vertex V p) : f.TightAt v := by
  obtain ⟨w,i,x⟩ := v
  exact tight_image h (copy p k F w i) f hf x

end FracDenom.Rings
