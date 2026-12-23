/-
Homogeneous inequalities with named variables, including the scale.
The conversion to a finite integer matrix inserts box rows.
-/
import FracDenom.Polytope

open Finset

namespace FracDenom.Diagram

abbrev Form (I : Type) := ℤ × (I → ℤ)

def unitForm {I : Type} : Form I := (1,0)

def var {I : Type} [DecidableEq I] (i : I) : Form I :=
  (0,fun j => if j = i then 1 else 0)

variable {I R : Type} [Fintype I] [DecidableEq I]

noncomputable def eval (s : ℝ) (x : I → ℝ) : Form I →+ ℝ where
  toFun a := (a.1:ℝ)*s + ∑ i, (a.2 i:ℝ)*x i
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib]
    ring

omit [DecidableEq I] in
@[simp] lemma eval_unit (s : ℝ) (x : I → ℝ) : eval s x unitForm = s := by
  simp [eval,unitForm]

@[simp] lemma eval_var (s : ℝ) (x : I → ℝ) (i : I) : eval s x (var i) = x i := by
  simp [eval,var,ite_mul]

def Condition (Q : R → Form I) (s : ℝ) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ s) ∧ ∀ r, eval s x (Q r) ≤ 0

abbrev Row (I R : Type) := (I × Bool) ⊕ R

def allRows (Q : R → Form I) : Row I R → Form I
  | .inl (i,false) => -var i
  | .inl (i,true) => var i - unitForm
  | .inr r => Q r

lemma condition_iff (Q : R → Form I) (s : ℝ) (x : I → ℝ) :
    Condition Q s x ↔ ∀ r, eval s x (allRows Q r) ≤ 0 := by
  constructor
  · rintro ⟨h,e⟩ (⟨i,_|_⟩|r)
    · simpa [allRows] using (h i).1
    · simpa [allRows] using (h i).2
    · exact e _
  · intro e
    exact ⟨fun i => ⟨by simpa [allRows] using e (.inl (i,false)),
      by simpa [allRows] using e (.inl (i,true))⟩,fun r => e (.inr r)⟩

variable {m : ℕ} (g : Fin m ≃ I) (Q : R → Form I)

def mat (r : Row I R) (i : Fin m) := (allRows Q r).2 (g i)
def rhs (r : Row I R) := -(allRows Q r).1

lemma matrix_iff (s : ℝ) (x : I → ℝ) :
    Condition Q s x ↔ ∀ r, Poly.val (mat g Q) r (x ∘ g) ≤ (rhs Q r : ℝ)*s := by
  rw [condition_iff]
  apply forall_congr'
  intro r
  simp only [eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Poly.val,mat,rhs,
    Function.comp_apply,Int.cast_neg,neg_mul]
  rw [← Equiv.sum_comp g (fun i => (↑((allRows Q r).2 i):ℝ) * x i)]
  constructor <;> intro he <;> linarith

omit [DecidableEq I] in
lemma divide (Q : R → Form I) {s : ℝ} (hs : 0 < s) {x : I → ℝ}
    (h : Condition Q s x) : Condition Q 1 (fun i => x i / s) := by
  refine ⟨fun i => ⟨div_nonneg (h.1 i).1 hs.le,(div_le_one hs).mpr (h.1 i).2⟩,?_⟩
  intro r
  have he : eval 1 (fun i => x i/s) (Q r) = eval s x (Q r) / s := by
    simp only [eval,AddMonoidHom.coe_mk,ZeroHom.coe_mk,← mul_div_assoc,
      ← Finset.sum_div,add_div,mul_one,mul_div_cancel_right₀ _ hs.ne']
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg (h.2 r) hs.le

lemma integral_iff (s : ℕ) (z : I → ℕ) :
    Condition Q s (fun i => z i) ↔
      ∀ r, ∑ i, mat g Q r i * (z (g i) : ℤ) ≤ rhs Q r * s := by
  rw [matrix_iff g]
  apply forall_congr'
  intro r
  simp only [Poly.val,Function.comp_apply]
  norm_cast

end FracDenom.Diagram
