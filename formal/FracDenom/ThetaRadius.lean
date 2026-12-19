/-
One radius works at all vertices. The disks are disjoint and avoid
the segments of all nonincident edges.
-/
import FracDenom.ThetaAngles
import FracDenom.PlanarCrossoverEmbed

open SimpleGraph Finset
namespace FracDenom.Theta
open PlanarEmbed PlanarDeg4Embed

variable {V : Type} {G : SimpleGraph V} {f : V → Pt} {ε : ℝ} {v u : V} {p q : Pt}

structure Safe (G : SimpleGraph V) (f : V → Pt) (ε : ℝ) : Prop where
  pos : 0 < ε
  far : ∀ x y z, x ≠ y → x ≠ z → (y = z ∨ G.Adj y z) →
    ∀ q ∈ ClosedSeg (f y) (f z), 4*ε^2 < distSq (f x) q

theorem radius [Fintype V] (h : IsStraightLineEmbedding G f) : ∃ ε, Safe G f ε := by
  classical
  let Bad := {xyz : V × V × V // xyz.1 ≠ xyz.2.1 ∧ xyz.1 ≠ xyz.2.2 ∧
    (xyz.2.1 = xyz.2.2 ∨ G.Adj xyz.2.1 xyz.2.2)}
  have off (t : Bad) : f t.val.1 ∉ ClosedSeg (f t.val.2.1) (f t.val.2.2) := by
    obtain ⟨⟨x,y,z⟩,ha,hb,hc⟩ := t
    rcases hc with e|e
    · change y = z at e
      subst z
      rintro ⟨a,_,_,he⟩
      have h' (a : ℝ) : segPoint (f y) (f y) a = f y := by unfold segPoint; ext <;> ring
      exact ha (h.1 (he.trans (h' a)))
    · exact h.2.1 _ _ _ e ha hb
  choose d hd he using fun t => exists_distSq_pos_seg (off t)
  obtain ⟨δ,hδ,hlt⟩ := PlanarCrossoverEmbed.exists_pos_lt_all d hd
  refine ⟨Real.sqrt δ / 2,by positivity,?_⟩
  intro x y z hx hy e q hq
  let t : Bad := ⟨(x,y,z),hx,hy,e⟩
  have := (hlt t).trans_le (he t q hq)
  rw [show 4*(Real.sqrt δ/2)^2 = δ by nlinarith [Real.sq_sqrt hδ.le]]
  exact this

namespace Safe
variable (h : Safe G f ε)
include h

theorem away (hne : v ≠ u) : 4*ε^2 < distSq (f v) (f u) :=
  h.far _ _ _ hne hne (Or.inl rfl) _ (first ..)

theorem solo (hv : distSq (f v) q ≤ ε^2) (hu : distSq (f u) q ≤ ε^2) : v = u := by
  by_contra hn
  have := h.away hn
  unfold distSq at *
  nlinarith [sq_nonneg ((f v).1+(f u).1-2*q.1),sq_nonneg ((f v).2+(f u).2-2*q.2)]

theorem ray (hne : v ≠ u) :
    ∃ s : ℝ, 0 < s ∧ s < 1/2 ∧
      circlePt (f v) ε (vecAngle (f u - f v)) = segPoint (f v) (f u) s := by
  have he := h.away hne
  have hz : f u - f v ≠ (0,0) := by
    intro e
    have : f u = f v := sub_eq_zero.mp e
    rw [this] at he
    simp [distSq] at he
    nlinarith
  let r := Real.sqrt ((f u - f v).1^2+(f u - f v).2^2)
  have hr : r^2 = distSq (f v) (f u) := by
    unfold r
    rw [Real.sq_sqrt (by positivity)]
    unfold distSq; dsimp; ring
  obtain ⟨hp,hv⟩ := vec_eq_norm_unitPt hz
  change 0 < r at hp
  have hu : f u = circlePt (f v) r (vecAngle (f u - f v)) := by
    have hx := congrArg Prod.fst hv
    have hy := congrArg Prod.snd hv
    unfold circlePt r
    dsimp at hx hy
    ext <;> dsimp <;> linarith
  refine ⟨ε/r,div_pos h.pos hp,(div_lt_iff₀ hp).mpr (by nlinarith [h.pos]),?_⟩
  calc
    _ = segPoint (f v) (circlePt (f v) r (vecAngle (f u - f v))) (ε/r) := by
      unfold segPoint circlePt
      ext <;> dsimp <;> field_simp <;> ring
    _ = _ := by rw [← hu]

end Safe

end FracDenom.Theta
