/-
Dilation of a nonnegative integer system. The bound on the dilation
of a summand is independent of the right-hand side.
-/
import FracDenom.FaceBasis

open Finset
namespace FracDenom.Excess
open LPBasis

variable {R C : Type} [Fintype R] [Fintype C] {M : R → C → ℤ} {b : R → ℤ}
    {x : C → ℝ} {z w : C → ℕ} {d : ℝ} {h j k : ℕ}

def Slice (M : R → C → ℤ) (b : R → ℤ) (d : ℝ) (x : C → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ i, ∑ l, (M i l : ℝ) * x l = d * b i

def Point (M : R → C → ℤ) (b : R → ℤ) (d : ℕ) (z : C → ℕ) : Prop :=
  ∀ i, ∑ l, (M i l : ℝ) * (z l : ℝ) = (d : ℝ) * b i

omit [Fintype R] in
theorem Point.real (hz : Point M b k z) : Slice M b k (fun l => (z l : ℝ)) :=
  ⟨fun _ => Nat.cast_nonneg _,hz⟩

omit [Fintype R] in
theorem Point.sub (hz : Point M b k z) (hw : Point M b j w) (hj : j ≤ k) (hl : w ≤ z) :
    Point M b (k-j) (z-w) := by
  intro i
  simp only [Pi.sub_apply,Nat.cast_sub (hl _),Nat.cast_sub hj,mul_sub,sum_sub_distrib,
    hz i,hw i,sub_mul]

omit [Fintype R] in
theorem Point.mul (hz : Point M b k z) (s : ℕ) : Point M b (s*k) (fun i => s*z i) := by
  intro i
  simp only [Nat.cast_mul,mul_left_comm (M i _ : ℝ) (s : ℝ),← Finset.mul_sum,hz i,mul_assoc]

theorem direction (hM : ∀ i l, M i l ^ 2 ≤ 1) (hp : 0 < h) (hr : Fintype.card R ≤ h)
    (hx : Slice M b d x) (hd : 0 < d) :
    ∃ j, 0 < j ∧ j ≤ rayBound h ∧ ∃ w, Point M b j w ∧ ∀ l, x l = 0 → w l = 0 := by
  let y l := x l / d
  have hf : Feas M b y := by
    refine ⟨fun i => div_nonneg (hx.1 i) hd.le,fun i => ?_⟩
    simp only [y,← mul_div_assoc,← Finset.sum_div,hx.2 i]
    field_simp
  obtain ⟨a,ha,hsub,_,j,hj,hb,hc⟩ := supported hM hp hr hf
  unfold Clears at hc
  choose w hw using hc
  refine ⟨j,hj,hb,w,?_,?_⟩
  · intro i
    simp only [← hw,mul_left_comm (M i _ : ℝ) (j : ℝ),← Finset.mul_sum,ha.2 i]
  intro i hi
  have := hw i
  rw [hsub i (by simp [y,hi]),mul_zero] at this
  exact_mod_cast this.symm

omit [Fintype R] in
theorem Slice.take (hx : Slice M b d x) (hw : Point M b j w)
    {t : ℝ} (hp : ∀ i, 0 ≤ x i + t * (-(w i : ℝ))) :
    Slice M b (d - t*j) (fun i => x i + t * (-(w i : ℝ))) := by
  refine ⟨hp,fun i => ?_⟩
  simp only [mul_neg,← sub_eq_add_neg,mul_sub,sum_sub_distrib,hx.2 i,
    mul_left_comm (M i _ : ℝ) t,← Finset.mul_sum,hw i,sub_mul,mul_assoc]

/-- A sufficiently high real solution dominates an integral solution
at a bounded positive dilation. No boundedness of the slice is required. -/
theorem extract (hM : ∀ i l, M i l ^ 2 ≤ 1) (hp : 0 < h) (hr : Fintype.card R ≤ h)
    (hx : Slice M b d x) (hd : ((supp x).card : ℝ) * rayBound h < d) :
    ∃ j, 0 < j ∧ j ≤ rayBound h ∧ ∃ w, Point M b j w ∧ ∀ i, (w i : ℝ) ≤ x i := by
  classical
  generalize he : (supp x).card = n
  induction n using Nat.strong_induction_on generalizing d x with
  | ind n ih =>
    obtain ⟨j,hj,hb,w,hw,hs⟩ := direction hM hp hr hx (lt_of_le_of_lt (by positivity) hd)
    by_cases h : ∀ i, (w i : ℝ) ≤ x i
    · exact ⟨j,hj,hb,w,hw,h⟩
    push Not at h
    obtain ⟨a,ha⟩ := h
    obtain ⟨t,ht,hn,hc⟩ := ratio_test x (fun i => -(w i : ℝ)) hx.1
      (fun i hi => by simp [hs i hi]) ⟨a,neg_neg_of_pos ((hx.1 a).trans_lt ha)⟩
    let y i := x i + t * (-(w i : ℝ))
    have hl : (supp y).card < n := by
      rw [← he]
      simpa [supp,y,loose] using hc
    have ht' : t < 1 := by
      have := hn a
      by_contra! h'
      nlinarith [hx.1 a]
    have hsub : ((supp y).card : ℝ) * rayBound h < d - t*j := by
      have hsize : ((supp y).card : ℝ) + 1 ≤ (supp x).card := by
        rw [he]; exact_mod_cast hl
      have he' : t * (j:ℝ) ≤ rayBound h := by
        calc
          _ ≤ 1 * (j:ℝ) := by gcongr
          _ ≤ _ := by rw [one_mul]; exact_mod_cast hb
      nlinarith [mul_le_mul_of_nonneg_right hsize (Nat.cast_nonneg (rayBound h) : (0:ℝ) ≤ _)]
    obtain ⟨k,hk,hb,z,hz,hle⟩ := ih _ hl (hx.take hw hn) hsub rfl
    exact ⟨k,hk,hb,z,hz,fun i => (hle i).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le (by simp)))⟩

theorem split [Nonempty C] (hM : ∀ i l, M i l ^ 2 ≤ 1) (hp : 0 < h) (hr : Fintype.card R ≤ h)
    (hz : Point M b k z) (hk : Fintype.card C * rayBound h < k) :
    ∃ j w, 0 < j ∧ j ≤ rayBound h ∧ j < k ∧ w ≤ z ∧
      Point M b j w ∧ Point M b (k-j) (z-w) := by
  classical
  have hd : ((supp (fun l => (z l : ℝ))).card : ℝ)*rayBound h < k := by
    exact_mod_cast lt_of_le_of_lt (Nat.mul_le_mul_right _ (card_le_univ _)) hk
  obtain ⟨j,hj,hb,w,hw,hs⟩ := extract hM hp hr hz.real hd
  have hl : w ≤ z := fun i => by exact_mod_cast hs i
  have hle := Nat.mul_le_mul_right (rayBound h) (show 1 ≤ Fintype.card C from Fintype.card_pos)
  rw [one_mul] at hle
  have ht := (hb.trans hle).trans_lt hk
  exact ⟨j,w,hj,hb,ht,hl,hw,hz.sub hw ht.le hl⟩

end FracDenom.Excess
