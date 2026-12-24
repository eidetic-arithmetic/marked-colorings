/-
Weighted counting on sets specified by predicates.
-/
import FracDenom.ProductDualWeights

open Finset SimpleGraph
namespace FracDenom.ProductDual

open scoped Classical
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ} {w : V → ℝ}

variable {P Q R : V → Prop}


def Free (G : SimpleGraph V) (P : V → Prop) :=
  ∀ ⦃u v⦄, P u → P v → ¬G.Adj u v

def near (G : SimpleGraph V) (P : V → Prop) (u : V) :=
  ∃ v, P v ∧ G.Adj u v

lemma Free.out (h : Free G P) {v : V} (a : P v) : ¬ near G P v := by
  rintro ⟨u,b,p⟩
  exact h a b p

variable [Fintype V]

noncomputable def mass (w : V → ℝ) (P : V → Prop) :=
  ∑ i, if P i then w i else 0

lemma nonneg (b : ∀ v, 0 ≤ w v) (P : V → Prop) : 0 ≤ mass w P :=
  sum_nonneg fun i _ => by split <;> simp [b]

lemma bound (h : Weight G w) (l : Free G P) : mass w P ≤ 1 := by
  rw [mass,← sum_filter]
  apply h.bound
  intro x u y v _ e
  exact l (mem_filter.mp u).2 (mem_filter.mp v).2 e

lemma mono (b : ∀ v, 0 ≤ w v) (h : ∀ v, P v → Q v) : mass w P ≤ mass w Q := by
  apply sum_le_sum
  intro i _
  split_ifs with p q <;> first | exact le_rfl | exact b i | exact (q (h _ p)).elim

lemma union (d : ∀ v, P v → ¬ Q v) :
    mass w (fun v => P v ∨ Q v) = mass w P + mass w Q := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases p : P i
  · simp [p,d i p]
  simp [p]

lemma complement (w : V → ℝ) (P : V → Prop) :
    mass w P + mass w (fun v => ¬ P v) = ∑ i, w i := by
  rw [← union (by tauto)]
  simp [mass,Classical.em]

theorem count [DecidableEq Ω] (L : V → Finset Ω) (D : Finset Ω) (w : V → ℝ) :
    (∑ o ∈ D, mass w (fun v => o ∈ L v)) = ∑ i, w i * #(L i ∩ D) := by
  unfold mass
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  have u : (∑ o ∈ D, if o ∈ L i then w i else 0) = w i * #(L i ∩ D) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm,inter_comm]
    rw [show D.filter (· ∈ L i) = D ∩ L i by ext; simp]
  rw [← u]
  apply sum_congr rfl
  intro o _
  by_cases p : o ∈ L i <;> simp [p]

end FracDenom.ProductDual
