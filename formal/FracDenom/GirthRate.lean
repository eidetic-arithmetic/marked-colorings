/-
Two bounds on the chance of missing a given large target set.
The first pays for the number of small source sets, the second
for the constant loss per selected vertex.
-/
import FracDenom.GirthChoice

open Finset
namespace FracDenom.Girth

def bonus (p : ℕ) := Nat.clog 2 (36*p^2*(4*p)^(2*p+1))
def quota (p : ℕ) := (2*p+1) + (4*p)*bonus p

noncomputable def miss (p n m : ℕ) : ℝ :=
  min (4*p*((m:ℝ)/n)) (1-1/(4*p))

variable {p n m : ℕ}

theorem miss_nn (hp : 0 < p) (n m : ℕ) : 0 ≤ miss p n m := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  exact le_min (by positivity)
    (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith)))

private theorem decay (hp : 0 < p) :
    (1-1/(4*(p:ℝ)))^(4*p) ≤ 1/2 := by
  have h : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hn : 0 ≤ (1:ℝ)-1/(4*p) :=
    sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  calc
    _ ≤ Real.exp (-(1/(4*(p:ℝ))))^(4*p) :=
      pow_le_pow_left₀ hn (by linarith [Real.add_one_le_exp (-(1/(4*(p:ℝ))))]) _
    _ = (Real.exp 1)⁻¹ := by
      rw [← Real.exp_nat_mul,← Real.exp_neg]
      congr 1
      push_cast
      field_simp
    _ ≤ _ := by
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])

theorem miss_quota (hp : 0 < p) (n m : ℕ) :
    miss p n m ^ quota p ≤ ((m:ℝ)/n)^(2*p+1) * (1/(36*p^2)) := by
  have h := miss_nn hp n m
  have ha : miss p n m ^ (4*p) ≤ 1/2 :=
    (pow_le_pow_left₀ h (min_le_right ..) _).trans (decay hp)
  have ht : (4*(p:ℝ))^(2*p+1) * (1/2)^bonus p ≤ 1/(36*p^2) := by
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul, mul_comm]
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (36*p^2*(4*p)^(2*p+1))
  unfold quota
  rw [pow_add, pow_mul]
  calc
    _ ≤ (4*p*((m:ℝ)/n))^(2*p+1) * (1/2)^bonus p :=
      mul_le_mul (pow_le_pow_left₀ h (min_le_left ..) _) (pow_le_pow_left₀ (by positivity) ha _)
        (by positivity) (by positivity)
    _ = ((m:ℝ)/n)^(2*p+1) * ((4*p)^(2*p+1) * (1/2)^bonus p) := by
      rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (by positivity)

theorem miss_cut (hp : 0 < p) (hm : m ≤ n) (hn : 0 < n)
    {l : ℕ} (hl : l ≤ 2*p*m) :
    miss p n m ^ (m*quota p) ≤ ((m:ℝ)/n)^m * ((m:ℝ)/n)^l * (1/(36*p^2))^m := by
  have he : (m:ℝ)/n ≤ 1 :=
    (div_le_one (by positivity)).mpr (by exact_mod_cast hm)
  rw [mul_comm m (quota p),pow_mul]
  refine le_trans (pow_le_pow_left₀ (pow_nonneg (miss_nn hp n m) _) (miss_quota hp n m) _) ?_
  rw [mul_pow, ← pow_mul, ← pow_add]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply pow_le_pow_of_le_one (by positivity) he
  rw [add_mul,one_mul]
  omega

theorem weight_total (hn : 0 < n) (m : ℕ) :
    ∑ A : Finset (Fin n), ((m:ℝ)/n)^A.card ≤ 3^m := by
  have h : (univ : Finset (Fin n)).powerset = univ := by ext; simp
  have he := prod_add_one (f := fun _ : Fin n => ((m:ℝ)/n)) univ
  simp only [h,prod_const,card_univ,Fintype.card_fin] at he
  rw [← he]
  calc
    _ ≤ (Real.exp ((m:ℝ)/n))^n :=
      pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
    _ = (Real.exp 1)^m := by
      rw [← Real.exp_nat_mul,← Real.exp_nat_mul,mul_one,mul_div_cancel₀ _ (by positivity)]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) _

theorem geometric (n : ℕ) : ∑ m ∈ Ico 1 (n+1), (1/4:ℝ)^m < 1 := by
  rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  suffices (∑ m ∈ range n, (1/4:ℝ)^(1+m)) ≤ 1/3 by linarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [show ∀ m : ℕ, 1+(m+1) = (1+m)+1 by intro; omega, pow_succ _ (1+_)]
    rw [← sum_mul]
    norm_num
    linarith

end FracDenom.Girth
