/-
The label just below an edge is constant as the cut moves through
its interior. Between two cuts, the change is the flux from the
intermediate vertices below the edge.
-/
import FracDenom.SweepCuts

open Finset
namespace FracDenom.Sweep.Plot
noncomputable section
open Classical

variable {V E : Type} {A : Arrows V E} (D : Plot A)
    {t u : ℝ} {e f : E}

def Below (e f : E) := ∃ t, D.Open t e ∧ D.Meets t f ∧ D.line f t < D.line e t

theorem apart_on (he : D.Open t e) (he' : D.Open u e)
    (hf : D.Meets t f) (hf' : D.Meets u f) (hne : e ≠ f)
    {v : ℝ} (hv : v ∈ Set.Icc t u) : D.line f v - D.line e v ≠ 0 := by
  exact sub_ne_zero.mpr (D.apart hne (he.1.trans_le hv.1) (hv.2.trans_lt he'.2)
    (hf.1.trans hv.1) (hv.2.trans hf'.2))

theorem compare (he : D.Open t e) (hf : D.Meets t f) :
    D.Below e f ↔ D.line f t < D.line e t := by
  refine ⟨?_,fun h => ⟨_,he,hf,h⟩⟩
  rintro ⟨u,he',hf',h⟩
  have hne : e ≠ f := by rintro rfl; exact (lt_irrefl _ h)
  by_contra! hn
  have hc := (D.cont f).sub (D.cont e)
  rcases le_total t u with hl|hl
  · obtain ⟨v,hv,hz⟩ := intermediate_value_Icc' hl hc.continuousOn
      (show (0:ℝ) ∈ Set.Icc (D.line f u-D.line e u) (D.line f t-D.line e t) from
        ⟨sub_nonpos.mpr h.le,sub_nonneg.mpr hn⟩)
    exact D.apart_on he he' hf hf' hne hv hz
  obtain ⟨v,hv,hz⟩ := intermediate_value_Icc hl hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (D.line f u-D.line e u) (D.line f t-D.line e t) from
      ⟨sub_nonpos.mpr h.le,sub_nonneg.mpr hn⟩)
  exact D.apart_on he' he hf' hf hne hv hz

def Step (e : E) (t u : ℝ) (v : V) :=
  t < D.x v ∧ D.x v < u ∧ D.y v < D.line e (D.x v)

theorem compare_vertex (he : D.Open t e) (he' : D.Open u e) (f : E)
    {v : V} (hv : v = A.l f ∨ v = A.r f) (hl : t < D.x v) (hr : D.x v < u) :
    D.Below e f ↔ D.y v < D.line e (D.x v) := by
  have hh : D.Open (D.x v) e := ⟨he.1.trans hl,hr.trans he'.2⟩
  rcases hv with rfl|rfl
  · rw [D.compare hh (show D.Meets (D.x (A.l f)) f from ⟨le_rfl,(D.right f).le⟩),D.left_at]
  rw [D.compare hh (show D.Meets (D.x (A.r f)) f from ⟨(D.right f).le,le_rfl⟩),D.right_at]

theorem move_vertex (he : D.Open t e) (he' : D.Open u e)
    (ht : D.Clear t) (h : t ≤ u) (w : E → Bit) (f : E)
    (v : V) (hv : v = A.l f ∨ v = A.r f) :
    (if D.x v < u then (if D.Below e f then w f else 0) else 0) -
    (if D.x v < t then (if D.Below e f then w f else 0) else 0) =
    if D.Step e t u v then w f else 0 := by
  unfold Step
  rcases lt_or_gt_of_ne (ht v) with h₁|h₁
  · simp [h₁,h₁.trans_le h,h₁.not_gt]
  by_cases h₂ : D.x v < u
  · simp [h₁,h₂,h₁.not_gt,D.compare_vertex he he' f hv h₁ h₂]
  simp [h₂,h₁.not_gt]

variable [Fintype E]

def lower (t : ℝ) (e : E) (w : Flow A) :=
  ∑ f ∈ D.active t, if D.Below e f then w.val f else (0 : Bit)

omit [Fintype E] in
theorem term (he : D.Open t e) (he' : D.Open u e) (ht : D.Clear t) (h : t ≤ u)
    (w : E → Bit) (f : E) :
    signed A (fun v => D.x v < u) (fun j => if D.Below e j then w j else 0) f -
    signed A (fun v => D.x v < t) (fun j => if D.Below e j then w j else 0) f =
    signed A (D.Step e t u) w f := by
  unfold signed
  rw [sub_sub_sub_comm]
  exact congrArg₂ (· - ·) (D.move_vertex he he' ht h w f _ (.inl rfl))
    (D.move_vertex he he' ht h w f _ (.inr rfl))

variable [Fintype V]

theorem transport (he : D.Open t e) (he' : D.Open u e)
    (ht : D.Clear t) (hu : D.Clear u) (h : t ≤ u) (w : Flow A) :
    D.lower u e w = D.lower t e w := by
  apply sub_eq_zero.mp
  rw [lower,lower,D.flux_at hu,D.flux_at ht,← sum_sub_distrib]
  refine Eq.trans (sum_congr rfl fun f _ => D.term he he' ht h w.val f) ?_
  exact no_flux A w.property _

theorem same (he : D.Open t e) (he' : D.Open u e)
    (ht : D.Clear t) (hu : D.Clear u) : D.lower t e = D.lower u e := by
  funext w
  rcases le_total t u with h|h
  · exact (D.transport he he' ht hu h w).symm
  exact D.transport he' he hu ht h w

end
end FracDenom.Sweep.Plot
