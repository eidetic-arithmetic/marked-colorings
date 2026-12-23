/-
Place the horizontal interval [0,w] on an old edge. Shrink
the perpendicular coordinate until the new drawing lies as
close as desired to its projection onto that edge.
-/
import FracDenom.EarPlane
import FracDenom.Seam

open SimpleGraph Filter Topology
namespace FracDenom.Seam
open PlanarEmbed PlanarDeg4Embed Theta

variable {A B : Pt} {w r : ℝ} {V : Type} {G : SimpleGraph V}

noncomputable def squeeze (A B : Pt) (w r : ℝ) (p : Pt) : Pt :=
  let q := segPoint A B (p.1/w)
  (q.1-r*p.2*(B.2-A.2),q.2+r*p.2*(B.1-A.1))

theorem flat (A B : Pt) (w : ℝ) (p : Pt) :
    squeeze A B w 0 p = segPoint A B (p.1/w) := by simp [squeeze]

theorem start (A B : Pt) (w r : ℝ) : squeeze A B w r (0,0) = A := by
  simp [squeeze,Theta.start]

theorem finish (A B : Pt) (r : ℝ) (hw : 0 < w) : squeeze A B w r (w,0) = B := by
  simp [squeeze,div_self hw.ne',Theta.finish]

theorem one_to_one (h : A ≠ B) (hw : 0 < w) (hr : 0 < r) :
    Function.Injective (squeeze A B w r) := by
  have hd := (distSq_pos_of_ne h).ne'
  intro x y e
  have hx := congrArg Prod.fst e
  have hy := congrArg Prod.snd e
  dsimp only [squeeze,segPoint] at hx hy
  have h₁ : (x.1/w-y.1/w)*distSq A B = 0 := by
    unfold distSq
    linear_combination (B.1-A.1)*hx+(B.2-A.2)*hy
  have h₂ : (x.2-y.2)*(r*distSq A B) = 0 := by
    unfold distSq
    linear_combination (A.2-B.2)*hx+(B.1-A.1)*hy
  exact Prod.ext ((div_left_inj₀ hw.ne').mp (sub_eq_zero.mp ((mul_eq_zero.mp h₁).resolve_right hd)))
    (sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_right (mul_ne_zero hr.ne' hd)))

theorem mix (A B : Pt) (w r : ℝ) (x y : Pt) (t : ℝ) :
    segPoint (squeeze A B w r x) (squeeze A B w r y) t =
    squeeze A B w r (segPoint x y t) := by
  unfold squeeze segPoint
  ext <;> dsimp <;> ring

theorem preserve {f : V → Pt} (hf : IsStraightLineEmbedding G f)
    (h : A ≠ B) (hw : 0 < w) (hr : 0 < r) :
    IsStraightLineEmbedding G (fun i => squeeze A B w r (f i)) := by
  have hi := one_to_one h hw hr
  refine ⟨hi.comp hf.1,?_,?_⟩
  · rintro i j k e hu hv ⟨t,ht,ht',he⟩
    rw [mix] at he
    exact hf.2.1 i j k e hu hv ⟨t,ht,ht',hi he⟩
  intro i j k l e d h₁ h₂ h₃ h₄
  apply Set.disjoint_left.mpr
  rintro x ⟨t,ht,ht',he⟩ ⟨u,hu,hu',hd⟩
  rw [mix] at he hd
  exact Set.disjoint_left.mp (hf.2.2 _ _ _ _ e d h₁ h₂ h₃ h₄)
    (show segPoint (f i) (f j) t ∈ ClosedSeg (f i) (f j) from ⟨t,ht,ht',rfl⟩)
    ⟨u,hu,hu',hi (he.symm.trans hd)⟩

theorem small [Fintype V] (A B : Pt) (w : ℝ) (f : V → Pt) {δ : ℝ} (hd : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, distSq (squeeze A B w 0 (f i)) (squeeze A B w r (f i)) < δ := by
  have h (i : V) : ∀ᶠ r : ℝ in 𝓝[>] 0,
      distSq (squeeze A B w 0 (f i)) (squeeze A B w r (f i)) < δ := by
    let g := fun r => distSq (squeeze A B w 0 (f i)) (squeeze A B w r (f i))
    have hc : Continuous g := by unfold g distSq squeeze; dsimp; fun_prop
    have h₀ : g 0 < δ := by simpa [g,distSq] using hd
    exact ((hc.continuousAt.eventually (gt_mem_nhds h₀)) : ∀ᶠ r in 𝓝 (0:ℝ), g r < δ).filter_mono
      nhdsWithin_le_nhds
  exact ((eventually_mem_nhdsWithin.and (eventually_all.mpr h)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioi (0:ℝ) ∧ ∀ i,
      distSq (squeeze A B w 0 (f i)) (squeeze A B w r (f i)) < δ).exists

theorem close_segments {a b c d : Pt} {δ t : ℝ}
    (ha : distSq a c < δ) (hb : distSq b d < δ) (ht : 0 ≤ t) (hu : t ≤ 1) :
    distSq (segPoint a b t) (segPoint c d t) < δ := by
  let x : Pt := (a.1-c.1,a.2-c.2)
  let y : Pt := (b.1-d.1,b.2-d.2)
  have h := distSq_segPoint_le (0,0) x y ht hu
  have e : distSq (0,0) (segPoint x y t) = distSq (segPoint a b t) (segPoint c d t) := by
    unfold distSq segPoint x y; ring
  rw [e,show distSq (0,0) x = distSq a c by simp [distSq,x]; ring,
    show distSq (0,0) y = distSq b d by simp [distSq,y]; ring] at h
  rcases lt_or_eq_of_le ht with ht|rfl
  · nlinarith
  simpa [Theta.start] using ha

end FracDenom.Seam
