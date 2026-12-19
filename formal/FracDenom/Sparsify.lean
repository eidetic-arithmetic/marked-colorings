/-
Keep all prescribed loads of a nonnegative real vector, reduce the
total mass weakly, and keep at most one supported column per row.
All columns of the new support belonged to the original support.
-/
import FracDenom.RatioTest

open Finset
set_option linter.unusedSectionVars false

namespace FracDenom.Loads
noncomputable section
open Classical
variable {R C : Type} [Fintype C] [Fintype R]

def support (x : C → ℝ) := univ.filter fun j => x j ≠ 0
def value (M : R → C → ℝ) (x : C → ℝ) (r : R) := ∑ j, M r j * x j

lemma null_vector (M : R → C → ℝ) (x : C → ℝ)
    (h : Fintype.card R < (support x).card) :
    ∃ d : C → ℝ, (∀ j, x j = 0 → d j = 0) ∧
      (∀ r, value M d r = 0) ∧ (∃ j, d j < 0) ∧ ∑ j, d j ≤ 0 := by
  let A : Matrix R (support x) ℝ := Matrix.of fun i j => M i j.1
  have hker : A.mulVecLin.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    simpa only [Module.finrank_fintype_fun_eq_card,Fintype.card_coe] using h)
  obtain ⟨v,hv,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  let d (j : C) := if hj : j ∈ support x then v ⟨j,hj⟩ else 0
  have he (j : support x) : d j = v j := by simp [d,j.2]
  have hd (j) (hj : x j = 0) : d j = 0 := by simp [d,support,hj]
  have hn : ∃ j, d j ≠ 0 := by
    by_contra! hz
    exact hne (funext fun j => (he j).symm.trans (hz _))
  have hm (r) : value M d r = 0 := by
    have hk : ∑ j : support x, M r j * v j = 0 := congrFun (LinearMap.mem_ker.mp hv) r
    unfold value
    have hs : ∑ j ∈ support x, M r j * d j = ∑ j, M r j * d j :=
      sum_filter_of_ne fun j _ hne hz => hne (by rw [hd j hz,mul_zero])
    rw [← hs,Finset.sum_subtype _ (fun _ => Iff.rfl) (fun j => M r j * d j)]
    simpa only [he] using hk
  have choose_neg (e : C → ℝ) (hn : ∃ j, e j ≠ 0) (h : ∑ j, e j ≤ 0) : ∃ j, e j < 0 := by
    by_contra! hz
    obtain ⟨j,hj⟩ := hn
    exact h.not_gt (sum_pos' (fun i _ => hz i) ⟨j,mem_univ _,(hz j).lt_of_ne hj.symm⟩)
  by_cases ht : ∑ j, d j ≤ 0
  · exact ⟨d,hd,hm,choose_neg d hn ht,ht⟩
  · have ht' : ∑ j, -d j ≤ 0 := by rw [sum_neg_distrib]; linarith
    refine ⟨fun j => -d j,fun j hj => by simp [hd j hj],fun i => ?_,
      choose_neg _ (by simpa using hn) ht',ht'⟩
    simpa [value] using hm i

structure Reduces (M : R → C → ℝ) (x y : C → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ y j
  sub : ∀ j, x j = 0 → y j = 0
  same : ∀ r, value M y r = value M x r
  total : ∑ j, y j ≤ ∑ j, x j

theorem sparsify (M : R → C → ℝ) (x : C → ℝ) (hx : ∀ j, 0 ≤ x j) :
    ∃ y, Reduces M x y ∧ (support y).card ≤ Fintype.card R := by
  have hex : ∃ n, ∃ y, Reduces M x y ∧ (support y).card = n :=
    ⟨_,x,⟨hx,fun _ h => h,fun _ => rfl,le_rfl⟩,rfl⟩
  obtain ⟨y,hy,hcard⟩ := Nat.find_spec hex
  refine ⟨y,hy,?_⟩
  by_contra! hc
  obtain ⟨d,hd,hm,hn,ht⟩ := null_vector M y hc
  obtain ⟨t,hpos,hnn,hsmall⟩ := ratio_test y d hy.nonneg hd hn
  let z j := y j + t * d j
  have hz : Reduces M x z := by
    refine ⟨hnn,fun j hj => ?_,fun r => ?_,?_⟩
    · simp [z,hd _ (hy.sub j hj),hy.sub j hj]
    · rw [← hy.same r]
      have hr (j) : M r j * z j = M r j * y j + t * (M r j * d j) := by unfold z; ring
      simp only [value,hr,sum_add_distrib,← Finset.mul_sum]
      rw [show ∑ j, M r j * d j = 0 from hm r,mul_zero,add_zero]
    · simp only [z,sum_add_distrib,← Finset.mul_sum]
      exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hpos.le ht)) hy.total
  have hmin : (support y).card ≤ (support z).card :=
    hcard.trans_le (Nat.find_min' hex ⟨z,hz,rfl⟩)
  exact hmin.not_gt (by simpa [loose,support,z] using hsmall)

end
end FracDenom.Loads
