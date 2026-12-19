/-
The midpoint of an edge can move a little without either half
reaching any old segment disjoint from its endpoint.
-/
import FracDenom.EarGraph

open SimpleGraph Finset
namespace FracDenom.Ear
open Theta PlanarEmbed PlanarDeg4Embed PlanarCrossoverGeom

variable {V : Type} {G : SimpleGraph V} {a b x y u v : V} {f : V → Pt} {p q : Pt}

abbrev Piece (G : SimpleGraph V) (x y : V) := x = y ∨ G.Adj x y

theorem singleton (h : p ∈ ClosedSeg q q) : p = q := by
  obtain ⟨z,_,_,rfl⟩ := h
  unfold segPoint; ext <;> ring

theorem pieces (h : IsStraightLineEmbedding G f) (e : Piece G x y) (d : Piece G u v)
    (ha : Apart x y u v) : Disjoint (ClosedSeg (f x) (f y)) (ClosedSeg (f u) (f v)) := by
  rcases e with rfl | e <;> rcases d with rfl|d
  · exact Set.disjoint_left.mpr fun _ hp hq => ha.1 (h.1 ((singleton hp).symm.trans (singleton hq)))
  · exact Set.disjoint_left.mpr fun _ hp hq => h.2.1 _ _ _ d ha.1 ha.2.1 ((singleton hp) ▸ hq)
  · exact Set.disjoint_left.mpr fun _ hp hq =>
      h.2.1 _ _ _ e ha.1.symm ha.2.2.1.symm ((singleton hq) ▸ hp)
  · exact h.2.2 x y u v e d ha.1 ha.2.1 ha.2.2.1 ha.2.2.2

noncomputable def midpoint (a b : Pt) := segPoint a b (1/2)
theorem mid_sym (a b : Pt) : midpoint a b = midpoint b a := by
  unfold midpoint segPoint; ext <;> ring

theorem half_point (h : p ∈ ClosedSeg (f a) (midpoint (f a) (f b))) (hne : f a ≠ f b) :
    p ∈ ClosedSeg (f a) (f b) ∧ p ≠ f b := by
  obtain ⟨s,hs,hs',rfl⟩ := h
  have eq : segPoint (f a) (midpoint (f a) (f b)) s = segPoint (f a) (f b) (s/2) := by
    unfold midpoint segPoint; ext <;> ring
  rw [eq]
  refine ⟨⟨s/2,by linarith,by linarith,rfl⟩,fun e => ?_⟩
  have := Theta.unique hne (e.trans (Theta.finish ..).symm)
  linarith

def Clear (G : SimpleGraph V) (f : V → Pt) (a : V) (q : Pt) :=
  ∀ x y, x ≠ a → y ≠ a → Piece G x y →
    Disjoint (ClosedSeg (f a) q) (ClosedSeg (f x) (f y))

theorem clear_mid (h : IsStraightLineEmbedding G f) (e : G.Adj a b) :
    Clear G f a (midpoint (f a) (f b)) := by
  intro x y hx hy d
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨hp',hn⟩ := half_point hp (h.1.ne e.ne)
  have hc {x y : V} (ha : x ≠ a) (d : Piece G x y) (hy : y = b)
      (hu : p ∈ ClosedSeg (f x) (f y)) : False := by
    subst y
    rcases d with rfl|d
    · exact hn (singleton hu)
    exact ha (rays h d.symm e.symm (ClosedSeg_symm hu) (ClosedSeg_symm hp') hn)
  by_cases he : x = b
  · exact hc hy (d.imp Eq.symm Adj.symm) he (ClosedSeg_symm hq)
  by_cases hf : y = b
  · exact hc hx d hf hq
  exact Set.disjoint_left.mp (pieces h (.inr e) d (Apart.flip ⟨hx,he,hy,hf⟩)) hp' hq

theorem move_estimate (a p q : Pt) {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1) :
    distSq (segPoint a p z) (segPoint a q z) ≤ distSq p q := by
  have he : distSq (segPoint a p z) (segPoint a q z) = z^2*distSq p q := by
    unfold distSq segPoint; ring
  rw [he]
  exact mul_le_of_le_one_left (distSq_nonneg ..) (by nlinarith)

variable [Fintype V]

theorem Clear.open_disk (h : Clear G f a p) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q, distSq p q < δ → Clear G f a q := by
  classical
  let Bad := {xy : V × V // xy.1 ≠ a ∧ xy.2 ≠ a ∧ Piece G xy.1 xy.2}
  choose d hd he using fun i : Bad =>
    exists_distSq_pos_segs (h i.val.1 i.val.2 i.2.1 i.2.2.1 i.2.2.2)
  obtain ⟨r,hr,hl⟩ := PlanarCrossoverEmbed.exists_pos_lt_all d hd
  refine ⟨r,hr,fun q hq x y hx hy e => Set.disjoint_left.mpr ?_⟩
  rintro u ⟨z,hz,hz',rfl⟩ hu
  let i : Bad := ⟨(x,y),hx,hy,e⟩
  have hh := he i _ (show segPoint (f a) p z ∈ ClosedSeg (f a) p from ⟨z,hz,hz',rfl⟩) _ hu
  exact (hl i).not_ge (hh.trans ((move_estimate _ _ _ hz hz').trans hq.le))

theorem generic (hi : Function.Injective f) (c : Pt) {δ : ℝ} (hd : 0 < δ) :
    ∃ q : Pt, distSq c q < δ ∧ ∀ x y, x ≠ y → crossR (f x) (f y) q ≠ 0 := by
  classical
  let L (z : V × V) : ℝ × ℝ × ℝ :=
    ((f z.2).2-(f z.1).2,-((f z.2).1-(f z.1).1),
      (f z.1).1*(f z.2).2-(f z.1).2*(f z.2).1)
  let E := univ.filter fun z : V × V => z.1 ≠ z.2
  have ok : ∀ l ∈ E.toList.map L, l.1 ≠ 0 ∨ l.2.1 ≠ 0 := by
    intro l hl
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
    have he := (mem_filter.mp (mem_toList.mp hz)).2
    by_contra! h
    dsimp [L] at h
    exact he (hi (Prod.ext (by linarith) (by linarith)))
  obtain ⟨q,hq,he⟩ := exists_pt_avoiding_lines c (Real.sqrt_pos.mpr hd) _ ok
  rw [Real.sq_sqrt hd.le] at hq
  refine ⟨q,hq,fun x y hxy h => ?_⟩
  have hm : (x,y) ∈ E.toList := mem_toList.mpr (mem_filter.mpr ⟨mem_univ _,hxy⟩)
  apply he _ (List.mem_map_of_mem (f := L) hm)
  unfold crossR at h
  dsimp [L]
  linarith

end FracDenom.Ear
