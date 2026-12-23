/-
One system of inequalities. The first control gives a common error
budget, and each other control bounds the mass on the generators
excluded by a single switch.
-/
import FracDenom.DiagramRows
import FracDenom.DiagramHull

open Finset
namespace FracDenom.Diagram

abbrev Index (J R : Type) (m : ℕ) := Option J ⊕ Fin m ⊕ R
abbrev Checks (J : Type) (m : ℕ) := Bool ⊕ (Fin m × Bool) ⊕ J

variable {J R : Type} {m : ℕ} {M : Family J m}

abbrev ctrl (j : Option J) : Index J R m := .inl j
abbrev out (i : Fin m) : Index J R m := .inr (.inl i)
abbrev coeff (r : R) : Index J R m := .inr (.inr r)

def put {B : Type} (z : Fin m → B) (t : R → B) (c : Option J → B) : Index J R m → B
  | .inl j => c j
  | .inr (.inl i) => z i
  | .inr (.inr r) => t r

namespace ListOf

variable [Fintype R] [DecidableEq J] (A : ListOf M R)

structure Feasible (L : ℕ) (s : ℝ) (x : Index J R m → ℝ) : Prop where
  box : ∀ i, 0 ≤ x i ∧ x i ≤ s
  bound : A.degree (x ∘ coeff) ≤ s
  fill : s - A.degree (x ∘ coeff) ≤ (↑(L+1:ℕ):ℝ)*x (ctrl none)
  close : ∀ i, |x (out i) - A.observation (x ∘ coeff) i| ≤ (↑(L+1:ℕ):ℝ)*x (ctrl none)
  gate : ∀ j, A.banned (x ∘ coeff) j ≤ x (ctrl (some j))

variable [DecidableEq R]

def total : Form (Index J R m) := ∑ r, (A.gen r).1 • var (coeff r)
def image (i : Fin m) : Form (Index J R m) := ∑ r, (A.gen r).2 i • var (coeff r)

def unused (j : J) : Form (Index J R m) :=
  ∑ r, if j ∈ A.label r then 0 else (A.gen r).1 • var (coeff r)

def rows (L : ℕ) : Checks J m → Form (Index J R m)
  | .inl false => A.total - unitForm
  | .inl true => unitForm - A.total - (L+1) • var (ctrl none)
  | .inr (.inl (i,false)) => var (out i) - A.image i - (L+1) • var (ctrl none)
  | .inr (.inl (i,true)) => A.image i - var (out i) - (L+1) • var (ctrl none)
  | .inr (.inr j) => A.unused j - var (ctrl (some j))

variable [Fintype J] (s : ℝ) (x : Index J R m → ℝ)

private lemma nat_real (n : ℕ) (x : ℝ) : n • x = (n:ℝ)*x := nsmul_eq_mul _ _

lemma total_eval : eval s x A.total = A.degree (x ∘ coeff) := by
  simp only [total,map_sum,map_nsmul,eval_var,nat_real,degree,Function.comp_apply]
  exact sum_congr rfl fun r _ => mul_comm _ _

lemma image_eval (i : Fin m) : eval s x (A.image i) = A.observation (x ∘ coeff) i := by
  simp only [image,map_sum,map_nsmul,eval_var,nat_real,observation,Function.comp_apply]
  exact sum_congr rfl fun r _ => mul_comm _ _

lemma unused_eval (j : J) : eval s x (A.unused j) = A.banned (x ∘ coeff) j := by
  rw [unused,map_sum]
  apply sum_congr rfl
  intro r _
  split
  · exact map_zero _
  · rw [map_nsmul,eval_var,nsmul_eq_mul]
    exact mul_comm _ _

theorem rows_iff (L : ℕ) : Condition (A.rows L) s x ↔ A.Feasible L s x := by
  constructor
  · rintro ⟨hx,he⟩
    refine ⟨hx,?_,?_,fun i => ?_,fun j => ?_⟩
    · simpa [rows,total_eval] using he (.inl false)
    · simpa only [rows,map_sub,map_nsmul,nat_real,eval_var,eval_unit,total_eval,sub_nonpos] using he (.inl true)
    · have h1 := he (.inr (.inl (i,false)))
      have h2 := he (.inr (.inl (i,true)))
      simp only [rows,map_sub,map_nsmul,nat_real,eval_var,image_eval,sub_nonpos] at h1 h2
      rw [abs_le]
      exact ⟨by linarith,h1⟩
    · simpa [rows,unused_eval] using he (.inr (.inr j))
  · intro e
    refine ⟨e.box,?_⟩
    rintro (_|⟨i,_⟩|j)
    · rename_i r
      cases r
      · simpa [rows,total_eval] using e.bound
      · simpa only [rows,map_sub,map_nsmul,nat_real,eval_var,eval_unit,total_eval,sub_nonpos] using e.fill
    · rename_i r
      have he := abs_le.mp (e.close i)
      cases r <;> simp only [rows,map_sub,map_nsmul,nat_real,eval_var,image_eval,sub_nonpos]
      · exact he.2
      · linarith [he.1]
    · simpa [rows,unused_eval] using e.gate j

end ListOf
end FracDenom.Diagram
