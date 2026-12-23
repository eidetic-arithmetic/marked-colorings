/-
The nonnegative real weights on the very same copies recover the
whole convex hull. Empty diagrams need no separate construction.
-/
import FracDenom.DiagramWeights

open Finset
namespace FracDenom.Diagram.ListOf
variable {J R : Type} {m : ℕ} {M : Family J m}
    [Fintype R] {A : ListOf M R} {T : Finset J} {s : ℝ} {t : R → ℝ}

lemma Weights.scale (ht : A.Weights T s t) {u : ℝ} (hu : 0 ≤ u) :
    A.Weights T (u*s) (fun r => u*t r) := by
  refine ⟨fun r => mul_nonneg hu (ht.pos r),
    fun r hr => ht.active r (right_ne_zero_of_mul hr),?_⟩
  simp only [degree,mul_assoc,← mul_sum,← ht.total]

lemma scale_obs (A : ListOf M R) (t : R → ℝ) (u : ℝ) (i : Fin m) :
    A.observation (fun r => u*t r) i = u*A.observation t i := by
  simp only [observation,mul_sum,mul_assoc]

lemma Weights.add {s' : ℝ} {t' : R → ℝ} (ht : A.Weights T s t) (ht' : A.Weights T s' t') :
    A.Weights T (s+s') (fun r => t r+t' r) := by
  refine ⟨fun r => add_nonneg (ht.pos r) (ht'.pos r),fun r hr => ?_,?_⟩
  · by_cases he : t r = 0
    · exact ht'.active r (by simpa [he] using hr)
    · exact ht.active r he
  · unfold degree
    rw [← ht.total,← ht'.total]
    simp [degree,add_mul,sum_add_distrib]

lemma Weights.hull (h : Regular M) (ht : A.Weights T 1 t) :
    A.observation t ∈ convexHull ℝ (slopes (M T)) := by
  classical
  let S := univ.filter fun r => t r ≠ 0
  let w (r) := t r * (A.gen r).1
  have hw (r) (_ : r ∈ S) : 0 ≤ w r := mul_nonneg (ht.pos r) (by positivity)
  have sum : ∑ r ∈ S, w r = 1 := by
    refine Eq.trans (sum_subset (subset_univ _) ?_) ht.total
    intro r _ hr
    simp only [S,mem_filter,mem_univ,true_and,not_ne_iff] at hr
    simp [w,hr]
  have hm (r) (hr : r ∈ S) : slope (A.gen r) ∈ convexHull ℝ (slopes (M T)) :=
    subset_convexHull ℝ _ ⟨_,h.decreasing (ht.active r (mem_filter.mp hr).2)
      (A.member r),A.positive r,rfl⟩
  have he : A.observation t = ∑ r ∈ S, w r • slope (A.gen r) := by
    funext i
    rw [Finset.sum_apply]
    have hx : (∑ r ∈ S, t r * (A.gen r).2 i) = A.observation t i := by
      apply sum_subset (subset_univ _)
      intro r _ hr
      simp only [S,mem_filter,mem_univ,true_and,not_ne_iff] at hr
      rw [hr,zero_mul]
    rw [← hx]
    refine sum_congr rfl fun r _ => ?_
    have hp : (0:ℝ) < (A.gen r).1 := by exact_mod_cast A.positive r
    simp only [w,Pi.smul_apply,smul_eq_mul,slope]
    field_simp
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem hw sum hm

theorem from_hull (A : ListOf M R) {x : Fin m → ℝ} (hx : x ∈ convexHull ℝ (slopes (M T))) :
    ∃ t, A.Weights T 1 t ∧ A.observation t = x := by
  let P : Set (Fin m → ℝ) := {z | ∃ t, A.Weights T 1 t ∧ A.observation t = z}
  have hh : slopes (M T) ⊆ P := by
    rintro _ ⟨⟨s,z⟩,hm,hs,rfl⟩
    change 0 < s at hs
    obtain ⟨n,hn,he⟩ := (A.mem_iff T s z).mp hm
    have h1 := hn.scale (inv_nonneg.mpr (Nat.cast_nonneg s))
    rw [inv_mul_cancel₀ (by positivity)] at h1
    refine ⟨_,h1,funext fun i => ?_⟩
    rw [scale_obs,he,inv_mul_eq_div]
    rfl
  have hc : Convex ℝ P := by
    rintro _ ⟨t,ht,rfl⟩ _ ⟨t',ht',rfl⟩ a b ha hb hab
    have hf := (ht.scale ha).add (ht'.scale hb)
    rw [mul_one,mul_one,hab] at hf
    refine ⟨_,hf,funext fun i => ?_⟩
    simp [observation,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]
  exact convexHull_min hh hc hx

end FracDenom.Diagram.ListOf
