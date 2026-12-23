/-
Use the product of the local row bounds for integer summands
of arbitrary feasible points. The total at the root is additive.
-/
import FracDenom.TableHull
import FracDenom.ExcessRay

open Finset SimpleGraph
namespace FracDenom.Tree
open LPBasis Excess

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t k : ℕ}
    {B : V → Finset V} {rk : V → ℕ} {par : V → V} {r : V}

def height (t N : ℕ) := Nat.sqrt (limit t N)

def size (t N : ℕ) := ((2^(t+1)+1)*N)*height t N

theorem Plan.directions (p : Plan G t B rk par r) :
    SupportedAt (mat G B rk par) rhs (height t (Fintype.card V)) := by
  classical
  have hB : ∀ v, (B v).card ≤ t+1 := fun v => p.elim.size v (mem_univ _)
  have hm : ∀ v, v ∈ B v := fun v => p.elim.mem v (mem_univ _)
  intro d x hx hd
  let y l := x l / d
  have hf : Feas (mat G B rk par) rhs y := by
    refine ⟨fun i => div_nonneg (hx.1 i) hd.le,fun i => ?_⟩
    simp only [y,← mul_div_assoc,← Finset.sum_div,hx.2 i]
    field_simp
  obtain ⟨a,ha,hsub,j,hj,hb,hc⟩ := supported_prod (rowBound_pos B rk t)
    (row_sq_sharp hB hm (fun v e => (p.next v e).2)) hf
  have h : j ≤ height t (Fintype.card V) :=
    Nat.le_sqrt.mpr (by simpa only [← sq,limit] using hb.trans (prod_rowBound_le hB hm p.root))
  choose w hw using hc
  refine ⟨j,hj,h,w,?_,?_⟩
  · intro i
    simp only [← hw,mul_left_comm ((mat G B rk par i _ : ℤ):ℝ) (j : ℝ),← Finset.mul_sum,ha.2 i]
  intro i hi
  have := hw i
  rw [hsub i (by simp [y,hi]),mul_zero] at this
  exact_mod_cast this.symm

variable {z w : Col G B → ℕ}

theorem Plan.split (p : Plan G t B rk par r) (h : Point (mat G B rk par) rhs k z)
    (hk : size t (Fintype.card V) < k) :
    ∃ j w, 0 < j ∧ j ≤ height t (Fintype.card V) ∧ j < k ∧ w ≤ z ∧
      Point (mat G B rk par) rhs j w ∧ Point (mat G B rk par) rhs (k-j) (z-w) := by
  have : Nonempty (Col G B) := ⟨.inr r⟩
  refine split_by p.directions h (lt_of_le_of_lt ?_ hk)
  exact Nat.mul_le_mul_right _ (card_col (G := G) (B := B) (fun v => p.elim.size v (mem_univ _)))

noncomputable def total (r : V) (z : Col G B → ℕ) :=
  obj (cost G B r) (fun i => (z i:ℝ))

theorem total_add (h : w ≤ z) : total r w + total r (z-w) = total r z := by
  unfold total obj
  rw [← sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply,Nat.cast_sub (h i)]
  ring

end FracDenom.Tree
