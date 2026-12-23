/-
An old side misses the open region. Each new radial segment
lies inside except for a possible old endpoint. All three new
open regions miss every radial segment.
-/
import FracDenom.BalanceFace

noncomputable section
namespace FracDenom.Balance
open PlanarEmbed

variable {x y z p q w r s : Point}

theorem reverse_seg (h : w ∈ ClosedSeg p q) : w ∈ ClosedSeg q p := by
  obtain ⟨t,h₁,h₂,rfl⟩ := h
  exact ⟨1-t,by linarith,by linarith,by ext <;> simp only [segPoint] <;> ring⟩

theorem Gauge.zero (g : Gauge) (hp : g p = 0) (hq : g q = 0) (h : w ∈ ClosedSeg p q) :
    g w = 0 := by
  obtain ⟨t,_,_,rfl⟩ := h
  simp [g.along,hp,hq]

theorem Gauge.inward (g : Gauge) (hp : 0 ≤ g p) (hq : 0 < g q)
    {t : ℝ} (ht : 0 < t) (hu : t ≤ 1) : 0 < g (segPoint p q t) := by
  rw [g.along]
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) hp) (mul_pos ht hq)

namespace Face

theorem side (f : Face x y z) (hp : corner x y z p) (hq : corner x y z q)
    (h : w ∈ ClosedSeg p q) : ¬ f.inner w := by
  intro g
  have ha (hp : f.a p = 0) (hq : f.a q = 0) := g.1.ne' (f.a.zero hp hq h)
  have hb (hp : f.b p = 0) (hq : f.b q = 0) := g.2.1.ne' (f.b.zero hp hq h)
  have hc (hp : f.c p = 0) (hq : f.c q = 0) := g.2.2.ne' (f.c.zero hp hq h)
  rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;>
    first | exact ha f.ay f.ay | exact ha f.ay f.az | exact ha f.az f.ay |
      exact ha f.az f.az | exact hb f.bx f.bz | exact hb f.bz f.bx |
      exact hc f.cx f.cx | exact hc f.cx f.cy | exact hc f.cy f.cx

theorem distinguish (f : Face x y z) (hp : corner x y z p) :
    ∃ g : Gauge, g p = 1 ∧ ∀ q, corner x y z q → q ≠ p → g q = 0 := by
  rcases hp with rfl|rfl|rfl
  · exact ⟨f.a,f.ax,by rintro _ (rfl|rfl|rfl) h; exact (h rfl).elim; exact f.ay; exact f.az⟩
  · exact ⟨f.b,f.by',by rintro _ (rfl|rfl|rfl) h; exact f.bx; exact (h rfl).elim; exact f.bz⟩
  exact ⟨f.c,f.cz,by rintro _ (rfl|rfl|rfl) h; exact f.cx; exact f.cy; exact (h rfl).elim⟩

theorem separate (f : Face x y z) (hp : corner x y z p) (hq : corner x y z q)
    (hr : corner x y z r) (hs : corner x y z s)
    (pr : p ≠ r) (ps : p ≠ s) (qr : q ≠ r) (qs : q ≠ s) :
    Disjoint (ClosedSeg p q) (ClosedSeg r s) := by
  obtain ⟨g,hg,h₁⟩ := f.distinguish hp
  obtain ⟨j,hj,h₂⟩ := f.distinguish hq
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,_,_,rfl⟩ h
  have e := g.zero (h₁ _ hr pr.symm) (h₁ _ hs ps.symm) h
  have d := j.zero (h₂ _ hr qr.symm) (h₂ _ hs qs.symm) h
  rw [g.along,hg] at e
  by_cases eq : q = p
  · rw [eq,hg] at e
    linarith
  rw [h₁ _ hq eq] at e
  rw [j.along,hj,h₂ _ hp (Ne.symm eq)] at d
  linarith

theorem ray (f : Face x y z) (hp : corner x y z p ∨ p = center x y z)
    (h : w ∈ ClosedSeg p (center x y z)) :
    w = p ∨ f.inner w := by
  obtain ⟨t,ht,hu,rfl⟩ := h
  rcases ht.eq_or_lt with e|e
  · left; simp [← e,segPoint]
  have g := f.center_in
  have h₀ : 0 ≤ f.a p ∧ 0 ≤ f.b p ∧ 0 ≤ f.c p := by
    rcases hp with (rfl|rfl|rfl)|rfl
    · simp [f.ax,f.bx,f.cx]
    · simp [f.ay,f.by',f.cy]
    · simp [f.az,f.bz,f.cz]
    · exact ⟨g.1.le,g.2.1.le,g.2.2.le⟩
  exact .inr ⟨f.a.inward h₀.1 g.1 e hu,f.b.inward h₀.2.1 g.2.1 e hu,
    f.c.inward h₀.2.2 g.2.2 e hu⟩

theorem ray_misses (f : Face x y z) (hp : corner x y z p ∨ p = center x y z)
    (h : w ∈ ClosedSeg p (center x y z)) :
    ¬ f.one.inner w ∧ ¬ f.two.inner w ∧ ¬ f.three.inner w := by
  obtain ⟨t,_,ht,rfl⟩ := h
  have h₂ : (f.a p ≤ f.c p ∨ f.b p ≤ f.c p) ∧
      (f.a p ≤ f.b p ∨ f.c p ≤ f.b p) ∧ (f.b p ≤ f.a p ∨ f.c p ≤ f.a p) := by
    rcases hp with (rfl|rfl|rfl)|rfl <;>
      simp [f.ax,f.ay,f.az,f.bx,f.by',f.bz,f.cx,f.cy,f.cz,f.mid]
  simp only [one,two,three,turn,swap,child,inner,Gauge.sub,Gauge.triple,Gauge.along,
    f.mid.1,f.mid.2.1,f.mid.2.2]
  refine ⟨?_,?_,?_⟩
  · intro g
    rcases h₂.1 with i|i <;> linarith only [g,mul_le_mul_of_nonneg_left i (sub_nonneg.mpr ht)]
  · intro g
    rcases h₂.2.1 with i|i <;> linarith only [g,mul_le_mul_of_nonneg_left i (sub_nonneg.mpr ht)]
  intro g
  rcases h₂.2.2 with i|i <;> linarith only [g,mul_le_mul_of_nonneg_left i (sub_nonneg.mpr ht)]

end Face
end FracDenom.Balance
