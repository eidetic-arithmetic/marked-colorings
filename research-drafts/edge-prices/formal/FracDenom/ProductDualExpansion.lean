/-
An independent set forces a proportional amount of dual weight on its neighbors.
-/
import FracDenom.ProductDualMeasures

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable [Fintype V] [DecidableEq V]

variable {P Q R : V → Prop}


theorem capacity (w : V → ℝ) (h : ∀ Q, Free G Q → mass w Q ≤ k) :
    (∑ i, w i) ≤ fracChromaticNumber G * k := by
  obtain ⟨s,hs,⟨n,⟨Ω,i,rfl,⟨f⟩⟩,e⟩,_⟩ := small_tight_fold G
  have v : ∑ o : Ω, mass w (fun v => o ∈ f.colors v) ≤ ∑ _ : Ω, k :=
    sum_le_sum fun o _ => h _ fun _ _ a b p => Finset.disjoint_left.mp (f.separate p) a b
  rw [count f.colors univ w] at v
  simp only [inter_univ,f.size,← sum_mul,sum_const,card_univ,nsmul_eq_mul,e] at v
  apply le_of_mul_le_mul_right _ (show 0 < (s:ℝ) by exact_mod_cast hs)
  linarith

omit [DecidableEq V] in
lemma overlap (w : V → ℝ) (P Q : V → Prop) :
    mass (fun i => if P i then w i else 0) Q = mass w (fun i => P i ∧ Q i) := by
  apply sum_congr rfl
  intro i _
  by_cases p : P i <;> simp [p]

lemma residual (h : Weight G w) (i : Free G P) :
    mass w (fun v => ¬(P v ∨ near G P v)) ≤ fracChromaticNumber G * (1 - mass w P) := by
  apply capacity
  intro Q j
  rw [overlap,le_sub_iff_add_le',← union (fun _ _ t => t.1 (by tauto))]
  apply bound h
  intro a b u v e
  rcases u with p | ⟨t,p⟩ <;> rcases v with q | ⟨r,q⟩
  · exact i p q e
  · exact r (Or.inr ⟨a,p,e.symm⟩)
  · exact t (Or.inr ⟨b,q,e⟩)
  exact j p q e

theorem expansion (h : Optimal G w) (i : Free G P) :
    (fracChromaticNumber G-1)*mass w P ≤ mass w (near G P) := by
  have v := complement w (fun v => P v ∨ near G P v)
  rw [union (fun _ => i.out),h.value] at v
  linarith [residual h.toWeight i]

end FracDenom.ProductDual
