/-
Round down inside a nonnegative kernel subject to simultaneous capacities.
Taking one short integral direction at a time, lose at most one direction
per deleted column, plus the total overload measured in the same units.
-/
import FracDenom.KernelRay
import FracDenom.Sparsify

open Finset
namespace FracDenom.LPBasis
noncomputable section
open Classical

variable {R C I : Type} [Fintype C] [Fintype I] {x : C → ℝ}

omit [Fintype I] in
lemma short_ray_rows [Fintype R] {A : R → C → ℤ} (hA : ∀ i j, A i j ^ 2 ≤ 1)
    (hx : ∀ j, 0 ≤ x j) (ha : Balanced A x) (ht : 0 < ∑ j, x j) :
    ∃ m : C → ℕ, (∀ j, x j = 0 → m j = 0) ∧ Balanced A (fun j => (m j : ℝ)) ∧
      0 < ∑ j, m j ∧ ∑ j, m j ≤ rayBound (Fintype.card R + 1) := by
  let M : Option R → C → ℝ
    | none => fun _ => 1
    | some i => fun j => A i j
  obtain ⟨y,hy,hs⟩ := Loads.sparsify M x hx
  have hp : 0 < ∑ j, y j := by
    have h : ∑ j, y j = ∑ j, x j := by simpa [Loads.value,M] using hy.same none
    exact h.trans_gt ht
  have hb : Balanced A y := fun i => (hy.same (some i)).trans (ha i)
  rw [Fintype.card_option] at hs
  obtain ⟨m,hm,he⟩ := short_ray hA hy.nonneg hb hp hs
  exact ⟨m,fun j h => hm j (hy.sub j h),he⟩

def overload (T : I → Finset C) (x : C → ℝ) (b : I → ℕ) : ℝ :=
  ∑ i, max ((∑ j ∈ T i, x j) - b i) 0

omit [Fintype C] in
lemma overload_nonneg (T : I → Finset C) (x : C → ℝ) (b : I → ℕ) :
    0 ≤ overload T x b := sum_nonneg fun _ _ => le_max_right _ _

omit [Fintype C] in
/-- Take as many copies as all capacities allow. If a capacity
binds, charge the missed copies against its drop in overload. -/
private lemma charge (T : I → Finset C) (b : I → ℕ) {m : C → ℕ}
    {t : ℝ} (ht : 0 ≤ t) {y : C → ℝ}
    (hnn : ∀ j, 0 ≤ y j) (he : ∀ j, y j = x j - t * (m j : ℝ)) :
    ∃ k : ℕ, (k : ℝ) ≤ t ∧ (∀ i, k * ∑ j ∈ T i, m j ≤ b i) ∧
      t - k + overload T y (fun i => b i - k * ∑ j ∈ T i, m j) ≤ 1 + overload T x b := by
  let M i := ∑ j ∈ T i, m j
  let P (k : ℕ) := ∀ i, k * M i ≤ b i
  let k := Nat.findGreatest P ⌊t⌋₊
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) (by simp [P])
  have hkt : (k : ℝ) ≤ t := (Nat.cast_le.mpr (Nat.findGreatest_le _)).trans (Nat.floor_le ht)
  let c i := b i - k * M i
  let X i := max ((∑ j ∈ T i, x j) - b i) 0
  let Y i := max ((∑ j ∈ T i, y j) - c i) 0
  have hy (i) : Y i = max ((∑ j ∈ T i, x j) - b i - (t-k) * M i) 0 := by
    unfold Y c
    rw [Nat.cast_sub (hk i),Nat.cast_mul]
    congr 1
    simp only [he,sum_sub_distrib,← Finset.mul_sum,M,Nat.cast_sum]
    ring
  have hxy (i) : 0 ≤ X i - Y i := by
    rw [hy]
    exact sub_nonneg.mpr (max_le_max (sub_le_self _
      (mul_nonneg (sub_nonneg.mpr hkt) (Nat.cast_nonneg _))) le_rfl)
  refine ⟨k,hkt,hk,?_⟩
  change t - k + ∑ i, Y i ≤ 1 + ∑ i, X i
  have h : t - k - 1 ≤ ∑ i, (X i - Y i) := by
    by_cases h : t ≤ k + (1 : ℝ)
    · exact le_trans (by linarith : t - k - 1 ≤ 0) (sum_nonneg fun i _ => hxy i)
    have hk1 : k + 1 ≤ ⌊t⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hn : ¬ P (k+1) := Nat.findGreatest_is_greatest (Nat.lt_succ_self k) hk1
    unfold P at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    have hm : 1 ≤ M i := by
      by_contra! h
      rw [show M i = 0 by omega,mul_zero] at hi
      omega
    have hp : (1:ℝ) ≤ M i := by exact_mod_cast hm
    have hv : (b i:ℝ) < (k + (1:ℝ)) * M i := by exact_mod_cast hi
    refine le_trans ?_ (single_le_sum (fun i _ => hxy i) (mem_univ i))
    rw [hy,le_sub_iff_add_le,add_comm,← le_sub_iff_add_le]
    apply max_le
    · rw [le_sub_iff_add_le]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith
    · have hw : 0 ≤ ∑ j ∈ T i, y j := sum_nonneg fun j _ => hnn j
      have hz : ∑ j ∈ T i, y j = ∑ j ∈ T i, x j - t * M i := by
        simp only [he,sum_sub_distrib,← Finset.mul_sum,M,Nat.cast_sum]
      rw [le_sub_iff_add_le]
      refine le_trans ?_ (le_max_left _ _)
      nlinarith
  rw [sum_sub_distrib] at h
  linarith

/-- Integral packing with arbitrary, possibly overlapping upper bounds. -/
theorem peel [Fintype R] {A : R → C → ℤ} (hA : ∀ i j, A i j ^ 2 ≤ 1)
    (hx : ∀ j, 0 ≤ x j) (ha : Balanced A x) (T : I → Finset C) (b : I → ℕ) :
    ∃ z : C → ℕ, (∀ j, (z j : ℝ) ≤ x j) ∧ Balanced A (fun j => (z j : ℝ)) ∧
      (∀ i, ∑ j ∈ T i, z j ≤ b i) ∧
      (∑ j, x j) - ↑(∑ j, z j) ≤
        ((supp x).card + overload T x b) * rayBound (Fintype.card R + 1) := by
  let B : ℝ := rayBound (Fintype.card R + 1)
  have hb : 0 ≤ B := Nat.cast_nonneg _
  generalize hs : (supp x).card = n
  induction n using Nat.strong_induction_on generalizing x b with
  | ind n ih =>
    by_cases ht : 0 < ∑ j, x j
    swap
    · refine ⟨fun _ => 0,by simp [hx],fun i => by simp,fun i => by simp,?_⟩
      simp only [sum_const_zero,Nat.cast_zero,sub_zero]
      exact (le_of_not_gt ht).trans (mul_nonneg
        (add_nonneg (Nat.cast_nonneg _) (overload_nonneg _ _ _)) hb)
    obtain ⟨m,hm,hma,hpos,hbound⟩ := short_ray_rows hA hx ha ht
    let d j := -(m j : ℝ)
    have hd (j) (h : x j = 0) : d j = 0 := by simp [d,hm j h]
    have hneg : ∃ j, d j < 0 := by
      by_contra! h
      have hz (j) : m j = 0 := by simpa [d] using h j
      simp [hz] at hpos
    obtain ⟨t,ht,hnn,hlt⟩ := ratio_test x d hx hd hneg
    let y j := x j - t * (m j : ℝ)
    have hy (j) : 0 ≤ y j := by simpa only [d,mul_neg,← sub_eq_add_neg] using hnn j
    have hs' : (supp y).card < n := by
      rw [← hs]
      simpa [supp,loose,d,y,sub_eq_add_neg] using hlt
    have hay : Balanced A y := by
      intro i
      simp only [y,mul_sub,mul_left_comm (A i _ : ℝ) t,sum_sub_distrib,← Finset.mul_sum,
        ha i,hma i,mul_zero,sub_zero]
    obtain ⟨k,hkt,hk,hcharge⟩ := charge (x := x) (m := m) T b ht.le hy (fun _ => rfl)
    let b' (i) := b i - k * ∑ j ∈ T i, m j
    obtain ⟨z,hz,hza,hcap,hl⟩ := ih _ hs' hy hay b' rfl
    refine ⟨fun j => z j + k * m j,fun j => ?_,fun i => ?_,fun i => ?_,?_⟩
    · have h := hz j
      unfold y at h
      push_cast
      linarith [mul_le_mul_of_nonneg_right hkt (Nat.cast_nonneg (m j) : (0:ℝ) ≤ m j)]
    · push_cast
      simp only [mul_add,mul_left_comm (A i _ : ℝ) (k : ℝ),sum_add_distrib,
        ← Finset.mul_sum,hza i,hma i,mul_zero,add_zero]
    · rw [sum_add_distrib,← Finset.mul_sum]
      exact (Nat.add_le_add_right (hcap i) _).trans_eq (Nat.sub_add_cancel (hk i))
    · have htot : ∑ j, y j = (∑ j, x j) - t * (∑ j, m j : ℕ) := by
        simp only [y,sum_sub_distrib,← Finset.mul_sum,Nat.cast_sum]
      rw [htot] at hl
      have hc : ((supp y).card : ℝ) + 1 ≤ n := by exact_mod_cast hs'
      have hdrop : (t-k) + ((supp y).card + overload T y b') ≤ n + overload T x b := by
        change t - k + overload T y b' ≤ 1 + overload T x b at hcharge
        linarith
      have hmul := mul_le_mul_of_nonneg_right hdrop hb
      have hcost := mul_le_mul_of_nonneg_left (show ((∑ j, m j : ℕ) : ℝ) ≤ B from
        Nat.cast_le.mpr hbound) (sub_nonneg.mpr hkt)
      rw [sum_add_distrib,← Finset.mul_sum,Nat.cast_add,Nat.cast_mul]
      change _ ≤ _ * B at hl ⊢
      linarith

end
end FracDenom.LPBasis
