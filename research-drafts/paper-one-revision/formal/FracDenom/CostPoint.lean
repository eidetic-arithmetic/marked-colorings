/-
A support-minimal point below a given cost. No compactness or
existence of an optimum is needed. Zero costs are allowed.
-/
import FracDenom.FaceBasis

open Finset
namespace FracDenom.LPBasis
noncomputable section
open Classical

variable {R C : Type} [Fintype C] {M : R → C → ℤ} {b : R → ℤ}
    {x : C → ℝ} {c : C → ℤ}

def Rigid (M : R → C → ℤ) (x : C → ℝ) :=
  ∀ d : C → ℝ, (∀ j, x j = 0 → d j = 0) → Balanced M d → ∀ j, d j = 0

theorem cheaper (hc : ∀ j, 0 ≤ c j) (hx : Feas M b x) (hn : ¬ Rigid M x) :
    ∃ y, Feas M b y ∧ obj c y ≤ obj c x ∧ (∀ j, x j = 0 → y j = 0) ∧
      (supp y).card < (supp x).card := by
  unfold Rigid at hn
  push Not at hn
  obtain ⟨d,hs,hd,j,hj⟩ := hn
  have move (v : C → ℝ) (hv : ∀ i, x i = 0 → v i = 0) (he : Balanced M v)
      (hne : v j ≠ 0) (hcost : obj c v ≤ 0) :
      ∃ y, Feas M b y ∧ obj c y ≤ obj c x ∧ (∀ j, x j = 0 → y j = 0) ∧
        (supp y).card < (supp x).card := by
    have hdec : ∃ w : C → ℝ, (∀ i, x i = 0 → w i = 0) ∧ Balanced M w ∧
        obj c w ≤ 0 ∧ ∃ i, w i < 0 := by
      by_cases h : ∃ i, v i < 0
      · exact ⟨v,hv,he,hcost,h⟩
      push Not at h
      refine ⟨fun i => -v i,fun i hi => by simp [hv i hi],fun i => ?_,?_,
        j,neg_neg_of_pos (lt_of_le_of_ne (h j) (Ne.symm hne))⟩
      · simp only [mul_neg,sum_neg_distrib,he i,neg_zero]
      · simp only [obj,mul_neg,sum_neg_distrib,neg_nonpos]
        exact sum_nonneg fun i _ => mul_nonneg (by exact_mod_cast hc i) (h i)
    obtain ⟨w,hw,hm,hy,hneg⟩ := hdec
    obtain ⟨t,ht,hpos,hlt⟩ := ratio_test x w hx.1 hw hneg
    refine ⟨_,feas_add hx hm hpos,?_,fun i hi => by simp [hi,hw i hi],?_⟩
    · rw [obj_add]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos ht.le hy)
    · simpa [supp,loose] using hlt
  rcases le_total (obj c d) 0 with he|he
  · exact move d hs hd hj he
  · exact move (fun i => -d i) (fun i hi => by simp [hs i hi])
      (fun i => by simp only [mul_neg,sum_neg_distrib,hd i,neg_zero]) (neg_ne_zero.mpr hj)
      (by simpa [obj] using he)

theorem prune (hc : ∀ j, 0 ≤ c j) (hx : Feas M b x) :
    ∃ y, Feas M b y ∧ obj c y ≤ obj c x ∧ (∀ j, x j = 0 → y j = 0) ∧ Rigid M y := by
  generalize he : (supp x).card = n
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : Rigid M x
    · exact ⟨x,hx,le_rfl,fun _ => id,h⟩
    obtain ⟨z,hz,hl,hs,ht⟩ := cheaper hc hx h
    obtain ⟨y,hy,ho,hw,hr⟩ := ih _ (ht.trans_eq he) hz rfl
    exact ⟨y,hy,ho.trans hl,fun j h => hw j (hs j h),hr⟩

theorem Rigid.span (h : Rigid M x) :
    Submodule.span ℝ (Set.range fun (i : R) (j : {j // x j ≠ 0}) => (M i j.1 : ℝ)) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ, hker⟩ :=
    Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set e : {j // x j ≠ 0} → ℝ := fun j => φ (fun k => if j = k then 1 else 0)
  have hφe : ∀ y, φ y = ∑ j, y j * e j := fun y => by
    rw [LinearMap.pi_apply_eq_sum_univ]; simp [e, smul_eq_mul]
  let d : C → ℝ := fun j => if h : x j ≠ 0 then e ⟨j, h⟩ else 0
  have hde : ∀ j : {j // x j ≠ 0}, d j.1 = e j := fun j => by simp [d, j.2]
  have hs : ∀ j, x j = 0 → d j = 0 := fun j h => by simp [d, h]
  have hd : Balanced M d := by
    intro i
    have he := LinearMap.mem_ker.1 (hker (Submodule.subset_span ⟨i, rfl⟩))
    rw [hφe] at he
    rw [← he, ← sum_supp (x := x) (fun j => (M i j : ℝ) * d j)
      (fun j hj => by rw [hs j hj, mul_zero])]
    exact Finset.sum_congr rfl fun j _ => by rw [hde]
  refine hφ (LinearMap.ext fun y => ?_)
  rw [hφe, LinearMap.zero_apply]
  exact Finset.sum_eq_zero fun j _ => by rw [← hde,h _ hs hd,mul_zero]

theorem unique_of_span
    (h : Submodule.span ℝ (Set.range fun (i : R) (j : C) => (M i j : ℝ)) = ⊤)
    {y : C → ℝ} (hx : Feas M b x) (hy : Feas M b y) : x = y := by
  have he (f : C → ℝ) : ∑ j, f j * x j = ∑ j, f j * y j := by
    have hf : f ∈ Submodule.span ℝ (Set.range fun (i : R) (j : C) => (M i j : ℝ)) :=
      by rw [h]; trivial
    induction hf using Submodule.span_induction with
    | mem a ha => obtain ⟨i,rfl⟩ := ha; exact (hx.2 i).trans (hy.2 i).symm
    | zero => simp
    | add a b _ _ ha hb => simp only [Pi.add_apply,add_mul,sum_add_distrib,ha,hb]
    | smul r a _ ha => simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum,ha]
  ext i
  simpa using he (fun j => if j = i then 1 else 0)

theorem clear_of_span [Fintype R] (hM : ∀ i j, M i j ^ 2 ≤ 1)
    (h : Submodule.span ℝ (Set.range fun (i : R) (j : C) => (M i j : ℝ)) = ⊤)
    (hx : Feas M b x) :
    (supp x).card ≤ Fintype.card R ∧
      ∃ q, 0 < q ∧ q ≤ rayBound (Fintype.card R) ∧ Clears q x := by
  rcases (Nat.zero_le (Fintype.card R)).eq_or_lt with hz|hz
  · have := Fintype.card_eq_zero_iff.mp hz.symm
    have hy : Feas M b 0 := ⟨fun _ => le_rfl,fun i => isEmptyElim i⟩
    rw [unique_of_span h hx hy,← hz]
    exact ⟨by simp [supp],1,by decide,by simp [rayBound],fun _ => ⟨0,by simp⟩⟩
  obtain ⟨y,hy,_,hs,hq⟩ := supported hM hz le_rfl hx
  rw [unique_of_span h hx hy]
  exact ⟨hs,hq⟩

end
end FracDenom.LPBasis
