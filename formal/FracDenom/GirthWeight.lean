/-
Stability for nonnegative vertex weights. A lost unit of weight
pays for one unit outside the projected independent set and at most
two missing units inside it.
-/
import FracDenom.GirthFace

open SimpleGraph Finset
namespace FracDenom.Girth
open ColoringTransport

variable {P : Type} [Fintype P] [DecidableEq P] {p n : ℕ} {R : SimpleGraph P}
    {G : SimpleGraph (Point P n)} {I : Finset (Point P n)} {α : ℝ}

def large (p : ℕ) (I : Finset (Point P n)) := univ.filter fun v => n ≤ 2*p*count I v

@[simp] theorem mem_large {v : P} : v ∈ large p I ↔ n ≤ 2*p*count I v := by simp [large]

theorem Links.large_indep (h : Links R p G) (hn : 0 < n)
    (hi : G.IsIndepSet (I : Set (Point P n))) :
    R.IsIndepSet (large p I : Set P) := by
  intro v hv w hw _ e
  exact (h.small hi hn e (mem_large.mp hw)).not_ge (mem_large.mp hv)

noncomputable def volume (w : P → ℝ) (I : Finset (Point P n)) := ∑ x ∈ I, w x.1

theorem volume_sum (w : P → ℝ) (I : Finset (Point P n)) :
    volume w I = ∑ v, (count I v:ℝ)*w v := by
  have he : (univ : Finset (Point P n)).filter (fun x => x ∈ I) = I := by ext; simp
  unfold volume
  conv_lhs => rw [← he,sum_filter,Fintype.sum_prod_type]
  refine sum_congr rfl fun v _ => ?_
  rw [← sum_filter]
  change ∑ _ ∈ slice I v, w v = _
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem volume_full (n : ℕ) (w : P → ℝ) (T : Finset P) :
    volume w (preSet (Prod.fst : Point P n → P) T) = n * ∑ v ∈ T, w v := by
  rw [volume,preSet,sum_filter,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  rw [← sum_filter]
  simp

theorem Schedule.weight {a : P → ℕ} (s : Schedule R n a) (w : P → ℝ)
    (bound : ∀ T : Finset P, R.IsIndepSet (T : Set P) → ∑ v ∈ T, w v ≤ α) :
    ∑ v, (a v:ℝ)*w v ≤ n*α := by
  have e : ∑ i, ∑ v ∈ s.column i, w v = ∑ v, (a v:ℝ)*w v := by
    have hcol (i) : ∑ v ∈ s.column i, w v = ∑ v, if v ∈ s.column i then w v else 0 := by
      rw [sum_ite_mem,univ_inter]
    simp_rw [hcol]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← s.sum v,sum_mul]
    simp [ite_mul]
  rw [← e]
  simpa using sum_le_sum (s := univ) (fun i _ => bound _ (s.indep i))

theorem unselected (p : ℕ) (I : Finset (Point P n)) (T : Finset P) (v : P)
    (he : v ∈ T ↔ n ≤ 2*p*count I v) :
    count I v + count (I \ preSet (Prod.fst : Point P n → P) T) v ≤ boost p n (count I v) := by
  by_cases hv : v ∈ T
  · have h₁ : slice (I \ preSet (Prod.fst : Point P n → P) T) v = ∅ := by ext; simp [hv]
    simp only [count,h₁,card_empty,add_zero]
    exact to_boost (count_le I v) p
  · have h₁ : slice (I \ preSet (Prod.fst : Point P n → P) T) v = slice I v := by ext; simp [hv]
    rw [boost,ite_eq_left (lt_of_not_ge (mt he.mpr hv)),two_mul]
    unfold count; rw [h₁]

theorem Links.stability (h : Links R p G) (hp : 0 < p) (hn : 0 < n) (C : R.Coloring (Fin p))
    (w : P → ℝ) (hw : ∀ v, 0 ≤ w v)
    (bound : ∀ T : Finset P, R.IsIndepSet (T : Set P) → ∑ v ∈ T, w v ≤ α)
    (hi : G.IsIndepSet (I : Set (Point P n))) :
    let T := preSet (Prod.fst : Point P n → P) (large p I)
    volume w I + volume w (I \ T) ≤ n*α ∧
      volume w (T \ I) ≤ 2*(n*α - volume w I) := by
  intro T
  obtain ⟨s⟩ := h.scheduled hp hn C hi
  have he : volume w I + volume w (I \ T) ≤ n*α := by
    apply le_trans _ (s.weight w bound)
    rw [volume_sum,volume_sum,← sum_add_distrib]
    refine sum_le_sum fun v _ => ?_
    rw [← add_mul,← Nat.cast_add]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (unselected p I (large p I) v mem_large)) (hw v)
  refine ⟨he,?_⟩
  have ht : volume w T ≤ n*α := (volume_full _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (bound _ (h.large_indep hn hi)) (by positivity))
  have h₁ := sum_inter_add_sum_sdiff I T (fun x => w x.1)
  have h₂ := sum_inter_add_sum_sdiff T I (fun x => w x.1)
  rw [inter_comm T I] at h₂
  unfold volume at *
  linarith

end FracDenom.Girth
