/-
A cut is specified by the source and target labels, a nonempty
source set, and the holes on the target side.
-/
import FracDenom.GirthRate

open SimpleGraph Finset Classical
namespace FracDenom.Girth

abbrev Point (P : Type) (n : ℕ) := P × Fin n
abbrev Request (P : Type) (n p : ℕ) := (P × P) × Fin n × Fin (quota p)
abbrev Cut (P : Type) (n : ℕ) := (P × P) × Finset (Fin n) × Finset (Fin n)

variable {P : Type} {p n m : ℕ} {R : SimpleGraph P}

structure Threat (R : SimpleGraph P) (p : ℕ) (e : Cut P n) : Prop where
  link : R.Adj e.1.1 e.1.2
  pos : 0 < e.2.1.card
  large : n ≤ 2*p*(n-e.2.2.card)
  holes : e.2.2.card ≤ 2*p*e.2.1.card

def missed (G : SimpleGraph (Point P n)) (e : Cut P n) :=
  ∀ a ∈ e.2.1, ∀ b ∉ e.2.2, ¬ G.Adj (e.1.1,a) (e.1.2,b)

def required (t : Request P n p) (e : Cut P n) := t.1 = e.1 ∧ t.2.1 ∈ e.2.1

noncomputable def rate (t : Request P n p) (e : Cut P n) : ℝ :=
  if required t e then miss p n e.2.1.card else 1

theorem rate_nn (hp : 0 < p) (t : Request P n p) (e : Cut P n) : 0 ≤ rate t e := by
  unfold rate
  split
  · exact miss_nn hp _ _
  · exact zero_le_one

variable [Fintype P]

noncomputable def cuts (R : SimpleGraph P) (p n : ℕ) : Finset (Cut P n) :=
  univ.filter (Threat R p)

@[simp] theorem mem_cuts {e : Cut P n} : e ∈ cuts R p n ↔ Threat R p e := by simp [cuts]

theorem rate_total (e : Cut P n) :
    ∏ t : Request P n p, rate t e = miss p n e.2.1.card ^ (e.2.1.card * quota p) := by
  unfold rate
  rw [prod_ite,prod_const,prod_const,one_pow,mul_one]
  have he : (univ.filter (fun t : Request P n p => required t e)) =
      {e.1} ×ˢ (e.2.1 ×ˢ univ) := by
    ext x
    rw [mem_filter, mem_product, mem_product, mem_singleton]
    simp only [mem_univ,true_and,and_true,required]
  rw [he,card_product,card_product,card_singleton,one_mul,card_univ,Fintype.card_fin]

noncomputable def cost (p n m : ℕ) (e : Cut P n) : ℝ :=
  ((m:ℝ)/n)^e.2.1.card * ((m:ℝ)/n)^e.2.2.card * (1/(36*p^2))^m

private theorem account (hp : 0 < p) (hm : 0 < m) :
    (p:ℝ)^2 * (3^m * 3^m * (1/(36*p^2))^m) ≤ (1/4:ℝ)^m := by
  have h : 1 ≤ (p:ℝ)^2 := by exact_mod_cast (show 1 ≤ p^2 by exact Nat.one_le_pow _ _ hp)
  have ht := pow_le_pow_right₀ h (show 1 ≤ m from hm)
  rw [pow_one] at ht
  refine le_trans (mul_le_mul_of_nonneg_right ht (by positivity)) ?_
  rw [← mul_pow,← mul_pow,← mul_pow]
  have e : (p:ℝ)^2 * (3 * 3 * (1/(36*p^2))) = 1/4 := by field_simp; ring
  rw [e]

theorem cost_all (hP : Fintype.card P ≤ p) (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    ∑ e : Cut P n, cost p n m e ≤ (1/4:ℝ)^m := by
  let f (A : Finset (Fin n)) := ((m:ℝ)/n)^A.card
  have he : ∑ e : Cut P n, cost p n m e =
      (Fintype.card P:ℝ)^2 * ((∑ A, f A) * (∑ B, f B) * (1/(36*p^2))^m) := by
    change ∑ e : (P × P) × Finset (Fin n) × Finset (Fin n), cost p n m e = _
    rw [Fintype.sum_prod_type]
    simp only [cost,Fintype.sum_prod_type,← sum_mul,← mul_sum,sum_const,card_univ,
      Fintype.card_prod,nsmul_eq_mul,Nat.cast_mul]
    simp only [f,pow_two,mul_assoc]
  rw [he]
  have hf : 0 ≤ ∑ A, f A := sum_nonneg (fun _ _ => by unfold f; positivity)
  have hs : ∑ A, f A ≤ 3^m := weight_total hn m
  apply le_trans _ (account hp hm)
  apply mul_le_mul (show (Fintype.card P:ℝ)^2 ≤ (p:ℝ)^2 by gcongr) _ (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hs hs hf (by positivity)) (by positivity)

theorem total_risk (hP : Fintype.card P ≤ p) (hp : 0 < p) (hn : 0 < n) (R : SimpleGraph P) :
    ∑ e ∈ cuts R p n, ∏ t : Request P n p, rate t e < 1 := by
  have hf : ∀ e ∈ cuts R p n, e.2.1.card ∈ Ico 1 (n+1) := by
    intro e he
    exact mem_Ico.mpr ⟨(mem_cuts.mp he).pos,Nat.lt_succ_of_le
      ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩
  rw [← sum_fiberwise_of_maps_to (g := fun e : Cut P n => e.2.1.card) hf]
  refine lt_of_le_of_lt (sum_le_sum ?_) (geometric n)
  intro m hm
  refine le_trans ?_ (cost_all hP hp hn (mem_Ico.mp hm).1)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ ((cuts R p n).filter (fun e => e.2.1.card = m))) (by
    intro e _ _; unfold cost; positivity))
  apply sum_le_sum
  intro e he
  obtain ⟨ht,rfl⟩ := mem_filter.mp he
  rw [rate_total]
  exact miss_cut hp ((card_le_univ _).trans_eq (Fintype.card_fin n)) hn (mem_cuts.mp ht).holes

end FracDenom.Girth
