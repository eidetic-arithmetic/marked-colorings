/-
Extract a legal zero-sum submultiset from an unbalanced multiset with
forbidden elements. A single signed coordinate column per row accounts
for the imbalance.
-/
import FracDenom.Peel

open Finset
namespace FracDenom.LPBasis
variable {R C : Type} [Fintype C] [Fintype R] {A : R → C → ℤ} {x : C → ℕ} {d : ℕ}

theorem correct (hA : ∀ i j, A i j ^ 2 ≤ 1)
    (ha : ∀ i, |∑ j, (A i j : ℝ) * x j| ≤ d) (S : Finset C)
    (hs : ∑ j ∈ S, x j ≤ d) :
    ∃ z : C → ℕ, (∀ j, z j ≤ x j) ∧ Balanced A (fun j => (z j : ℝ)) ∧
      (∀ j ∈ S, z j = 0) ∧
      (∑ j, x j) - (∑ j, z j) ≤
        (Fintype.card C + Fintype.card R + (Fintype.card R+1)*d) * rayBound (Fintype.card R+1) := by
  classical
  let D i := ∑ j, (A i j : ℝ) * x j
  let s (i : R) : ℤ := if 0 ≤ D i then -1 else 1
  let M (i : R) := Sum.elim (A i) (fun j => if i = j then s i else (0:ℤ))
  let y := Sum.elim (fun j => (x j : ℝ)) (fun i => |D i|)
  have ym (i j) : M i j ^ 2 ≤ 1 := by
    cases j with
    | inl j => exact hA i j
    | inr j => simp only [M,Sum.elim_inr,s]; split_ifs <;> norm_num
  have yp : ∀ j, 0 ≤ y j := by rintro (j|i); exact Nat.cast_nonneg _; exact abs_nonneg _
  have he (i) : (s i : ℝ) * |D i| = -D i := by
    by_cases hi : 0 ≤ D i
    · simp [s,hi,abs_of_nonneg hi]
    · simp [s,hi,abs_of_neg (lt_of_not_ge hi)]
  have my : Balanced M y := by
    intro i
    rw [Fintype.sum_sum_type]
    simp only [M,y,Sum.elim_inl,Sum.elim_inr,Int.cast_ite,Int.cast_zero,ite_mul,zero_mul,
      sum_ite_eq,mem_univ,ite_true,he]
    exact add_neg_cancel _
  let T (_ : Unit) := S.disjSum (univ : Finset R)
  let K := Fintype.card C + Fintype.card R + (Fintype.card R + 1)*d
  have dh : ∑ i, |D i| ≤ (Fintype.card R : ℝ) * d := by
    simpa using (sum_le_sum (s := univ) (fun i _ => ha i))
  have hb : ((supp y).card : ℝ) + overload T y (fun _ => 0) ≤ K := by
    have h₁ : ((supp y).card : ℝ) ≤ (Fintype.card C : ℝ) + Fintype.card R := by
      exact_mod_cast (card_le_univ (supp y)).trans_eq Fintype.card_sum
    have h₂ : ∑ j ∈ S, (x j : ℝ) ≤ d := by exact_mod_cast hs
    have ht : overload T y (fun _ => 0) = ∑ j ∈ S, (x j : ℝ) + ∑ i, |D i| := by
      have hnn := sum_nonneg (s := T ()) (fun j _ => yp j)
      simp only [overload,Fintype.sum_unique,Nat.cast_zero,sub_zero]
      rw [max_eq_left hnn]
      exact Finset.sum_disjSum _ _ _
    rw [ht]
    unfold K; push_cast; linarith
  obtain ⟨z,hz,haz,hT,hl⟩ := peel ym yp my T (fun _ => 0)
  have hz0 (j) (hj : j ∈ T ()) : z j = 0 :=
    Nat.eq_zero_of_le_zero ((single_le_sum (fun j _ => Nat.zero_le (z j)) hj).trans (hT ()))
  have hzR (i : R) : z (.inr i) = 0 := hz0 _ (by simp [T])
  have hzC (j : C) : z (.inl j) ≤ x j := (Nat.cast_le (α := ℝ)).mp (hz (.inl j))
  refine ⟨fun j => z (.inl j),hzC,fun i => ?_,fun j hj => hz0 _ (by simp [T,hj]),?_⟩
  · have h := haz i
    rw [Fintype.sum_sum_type] at h
    simpa only [M,Sum.elim_inl,hzR,Nat.cast_zero,mul_zero,sum_const_zero,add_zero] using h
  · have hm := hl.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _))
    rw [Fintype.sum_sum_type y,Fintype.sum_sum_type z] at hm
    simp only [y,Sum.elim_inl,Sum.elim_inr,hzR,sum_const_zero,add_zero,← Nat.cast_sum] at hm
    have hd := sum_nonneg (s := univ) (fun i _ => abs_nonneg (D i))
    have h : ((∑ j, x j : ℕ) : ℝ) - (∑ j, z (.inl j) : ℕ) ≤
        (K : ℝ) * rayBound (Fintype.card R + 1) := by linarith
    rw [← Nat.cast_sub (sum_le_sum (fun j _ => hzC j))] at h
    exact_mod_cast h

end FracDenom.LPBasis
