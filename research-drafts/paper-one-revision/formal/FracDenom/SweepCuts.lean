/-
A vertical cut in a drawing with strictly increasing horizontal
coordinate on each edge. A signed weight sums to zero on every
cut exactly when it is a circulation.
-/
import FracDenom.SweepCycle

open Finset
namespace FracDenom.Sweep
noncomputable section
open Classical

variable {V E K : Type} {A : Arrows V E}

structure Plot (A : Arrows V E) where
  x : V → ℝ
  y : V → ℝ
  unique : Function.Injective x
  right : ∀ e, x (A.l e) < x (A.r e)
  line : E → ℝ → ℝ
  cont : ∀ e, Continuous (line e)
  left_at : ∀ e, line e (x (A.l e)) = y (A.l e)
  right_at : ∀ e, line e (x (A.r e)) = y (A.r e)
  apart : ∀ ⦃e f⦄, e ≠ f → ∀ ⦃t⦄, x (A.l e) < t → t < x (A.r e) →
    x (A.l f) ≤ t → t ≤ x (A.r f) → line f t ≠ line e t

namespace Plot
variable (D : Plot A) {t u : ℝ} {e f : E}
def Clear (t : ℝ) := ∀ v, D.x v ≠ t
def Open (t : ℝ) (e : E) := D.x (A.l e) < t ∧ t < D.x (A.r e)
def Meets (t : ℝ) (e : E) := D.x (A.l e) ≤ t ∧ t ≤ D.x (A.r e)

theorem weak (he : D.Open t e) : D.Meets t e := ⟨he.1.le,he.2.le⟩

variable [Fintype V]

theorem after (i : V) : ∃ t, D.Clear t ∧ ∀ v, D.x v < t ↔ D.x v ≤ D.x i := by
  let S := univ.filter fun v => D.x i < D.x v
  rcases S.eq_empty_or_nonempty with h|h
  · have hh (v) : D.x v ≤ D.x i := le_of_not_gt fun h' =>
      notMem_empty v (h ▸ (mem_filter.mpr ⟨mem_univ _,h'⟩ : v ∈ S))
    exact ⟨D.x i+1,fun v => by linarith [hh v],fun v => by constructor <;> intro <;> linarith [hh v]⟩
  obtain ⟨v,hv,hm⟩ := S.exists_min_image D.x h
  obtain ⟨t,hi,ht⟩ := exists_between (mem_filter.mp hv).2
  have hu (w) (hw : D.x i < D.x w) := ht.trans_le (hm w (mem_filter.mpr ⟨mem_univ _,hw⟩))
  refine ⟨t,fun w hw => ?_,fun w => ⟨fun h' => le_of_not_gt fun h => h'.not_ge (hu w h).le,
    fun h' => h'.trans_lt hi⟩⟩
  exact (hu w (hi.trans_eq hw.symm)).ne hw.symm

theorem before (i : V) : ∃ t, D.Clear t ∧ ∀ v, D.x v < t ↔ D.x v < D.x i := by
  let S := univ.filter fun v => D.x v < D.x i
  rcases S.eq_empty_or_nonempty with h|h
  · have hh (v) : D.x i ≤ D.x v := le_of_not_gt fun h' =>
      notMem_empty v (h ▸ (mem_filter.mpr ⟨mem_univ _,h'⟩ : v ∈ S))
    exact ⟨D.x i-1,fun v => by linarith [hh v],fun v => by constructor <;> intro <;> linarith [hh v]⟩
  obtain ⟨v,hv,hm⟩ := S.exists_max_image D.x h
  obtain ⟨t,ht,hi⟩ := exists_between (mem_filter.mp hv).2
  have hu (w) (hw : D.x w < D.x i) := (hm w (mem_filter.mpr ⟨mem_univ _,hw⟩)).trans_lt ht
  refine ⟨t,fun w hw => ?_,fun w => ⟨fun h' => h'.trans hi,hu w⟩⟩
  exact (hu w (hw.trans_lt hi)).ne hw

theorem middle (e : E) : ∃ t, D.Clear t ∧ D.Open t e := by
  obtain ⟨t,hc,he⟩ := D.after (A.l e)
  exact ⟨t,hc,(he _).mpr le_rfl,lt_of_le_of_ne
    (le_of_not_gt (fun h => (D.right e).not_ge ((he _).mp h))) (hc _).symm⟩

variable [Fintype E] [AddCommGroup K]

def active (t : ℝ) := univ.filter (D.Open t)

omit [Fintype V] in
theorem mem_active : e ∈ D.active t ↔ D.Open t e := by simp [active]

omit [Fintype V] in
theorem flux_at (ht : D.Clear t) (w : E → K) :
    ∑ e ∈ D.active t, w e = ∑ e, signed A (fun v => D.x v < t) w e := by
  rw [active,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  have h₁ := D.right e
  have h₂ := ht (A.r e)
  unfold signed Open
  split_ifs <;> simp <;> grind

theorem cuts (w : E → K) :
    Closed A w ↔ ∀ t, D.Clear t → ∑ e ∈ D.active t, w e = 0 := by
  constructor
  · exact fun h t ht => (D.flux_at ht w).trans (no_flux A h _)
  intro h i
  obtain ⟨t,ht,hu⟩ := D.before i
  obtain ⟨u,hv,hw⟩ := D.after i
  have ht' := h t ht
  have hu' := h u hv
  rw [D.flux_at ht,flux] at ht'
  rw [D.flux_at hv,flux] at hu'
  have he : (univ.filter fun v => D.x v < u) =
      insert i (univ.filter fun v => D.x v < t) := by
    ext v
    simp only [mem_filter,mem_insert,mem_univ,true_and,hu,hw]
    rw [le_iff_eq_or_lt,D.unique.eq_iff]
  rw [he,sum_insert (by simp [hu]),ht',add_zero] at hu'
  exact hu'

end Plot
end
end FracDenom.Sweep
