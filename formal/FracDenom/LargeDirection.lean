/-
If a nonnegative solution on an integral ray is sufficiently large,
one short integral direction fits strictly, with high multiplicity.
The large data belong on the right, outside the determinant.
-/
import FracDenom.FaceBasis

open Finset
namespace FracDenom.LPBasis
noncomputable section
open Classical

variable {C R : Type} [Fintype C] [Fintype R]
    {A : R → C → ℤ} {b : R → ℤ} {x : C → ℝ} {t : ℝ}

structure Along (A : R → C → ℤ) (b : R → ℤ) (x : C → ℝ) (t : ℝ) : Prop where
  pos : ∀ j, 0 ≤ x j
  value : ∀ i, ∑ j, (A i j:ℝ)*x j = t*(b i:ℝ)

theorem bound_pos (n : ℕ) : 0 < rayBound n := by
  apply Nat.sqrt_pos.mpr
  cases n with
  | zero => norm_num
  | succ n => exact pow_pos (Nat.succ_pos _) _

theorem Along.direction (hA : ∀ i j, A i j ^ 2 ≤ 1) (hb : ∃ i, b i ≠ 0)
    (hx : Along A b x t) (ht : 0 < t) :
    ∃ (v : C → ℕ) (q : ℕ), 0 < q ∧ q ≤ rayBound (Fintype.card R) ∧
      Along A b (fun j => (v j:ℝ)) q ∧ (∀ j, x j = 0 → v j = 0) ∧ ∃ j, 0 < v j := by
  obtain ⟨i,hi⟩ := hb
  have hh : Feas A b (fun j => x j/t) := by
    refine ⟨fun j => div_nonneg (hx.pos j) ht.le,fun k => ?_⟩
    simp only [← mul_div_assoc,← sum_div,hx.value,mul_div_cancel_left₀ _ ht.ne']
  obtain ⟨y,hy,hs,_,q,hq,hb',hc⟩ := supported hA (Fintype.card_pos_iff.mpr ⟨i⟩) le_rfl hh
  choose v hv using hc
  have he : Along A b (fun j => (v j:ℝ)) q := by
    refine ⟨fun j => Nat.cast_nonneg _,fun k => ?_⟩
    simp only [← hv,mul_left_comm (A k _:ℝ) (q:ℝ),← mul_sum,hy.2 k]
  refine ⟨v,q,hq,hb',he,?_,?_⟩
  · intro j hj
    have h := hv j
    rw [hs j (by simp [hj]),mul_zero] at h
    exact_mod_cast h.symm
  · by_contra! hn
    have hv0 (j) : v j = 0 := Nat.eq_zero_of_le_zero (hn j)
    have hc := he.value i
    simp [hv0,hq.ne',hi] at hc

omit [Fintype R] in
theorem Along.sub {u : ℝ} {y : C → ℝ} (h : Along A b x t) (e : Along A b y u) (r : ℝ)
    (hn : ∀ j, 0 ≤ x j - r*y j) :
    Along A b (fun j => x j - r*y j) (t-r*u) := by
  refine ⟨hn,fun i => ?_⟩
  simp only [mul_sub,mul_left_comm (A i _:ℝ) r,sum_sub_distrib,← mul_sum,h.value,e.value]
  ring

theorem Along.large (hA : ∀ i j, A i j ^ 2 ≤ 1) (hb : ∃ i, b i ≠ 0)
    (hx : Along A b x t) {D : ℕ}
    (ht : ((supp x).card:ℝ)*rayBound (Fintype.card R)*D < t) :
    ∃ (v : C → ℕ) (q : ℕ), 0 < q ∧ q ≤ rayBound (Fintype.card R) ∧
      Along A b (fun j => (v j:ℝ)) q ∧ ∀ j, v j ≠ 0 → (D:ℝ)*v j < x j := by
  generalize hs : (supp x).card = n
  induction n using Nat.strong_induction_on generalizing x t with
  | ind n ih =>
    obtain ⟨v,q,hq,hb',he,hh,j,hj⟩ := hx.direction hA hb (lt_of_le_of_lt
      (by positivity) ht)
    let d (i) := -(v i:ℝ)
    have hd (i) (h : x i = 0) : d i = 0 := by simp [d,hh i h]
    obtain ⟨r,hr,hpos,hlt⟩ := ratio_test x d hx.pos hd ⟨j,neg_neg_of_pos (by exact_mod_cast hj)⟩
    let y (i) := x i - r*(v i:ℝ)
    have hy (i) : 0 ≤ y i := by simpa [y,d,sub_eq_add_neg] using hpos i
    by_cases hm : (D:ℝ) < r
    · refine ⟨v,q,hq,hb',he,fun i hi => ?_⟩
      exact (mul_lt_mul_of_pos_right hm (by exact_mod_cast Nat.pos_of_ne_zero hi)).trans_le
        (sub_nonneg.mp (hy i))
    have hl : (supp y).card < (supp x).card := by
      simpa [supp,loose,y,d,sub_eq_add_neg] using hlt
    have hu : r*q ≤ (rayBound (Fintype.card R):ℝ)*D := by
      rw [mul_comm]
      exact mul_le_mul (by exact_mod_cast hb') (le_of_not_gt hm) hr.le (Nat.cast_nonneg _)
    have hg : ((supp y).card:ℝ)+1 ≤ (supp x).card := by exact_mod_cast hl
    have hw := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (rayBound (Fintype.card R)))) (Nat.cast_nonneg D)
    have ht' : ((supp y).card:ℝ)*rayBound (Fintype.card R)*D < t-r*q := by linarith
    obtain ⟨a,u,hp,hb'',ha,ht''⟩ := ih _ (hl.trans_eq hs) (hx.sub he r hy) ht' rfl
    refine ⟨a,u,hp,hb'',ha,fun i hi => (ht'' i hi).trans_le ?_⟩
    exact sub_le_self _ (mul_nonneg hr.le (Nat.cast_nonneg _))

end
end FracDenom.LPBasis
