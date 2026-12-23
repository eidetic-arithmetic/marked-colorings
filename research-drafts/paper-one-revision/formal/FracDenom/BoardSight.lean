/-
An empty quadrant makes simultaneous straight-line tests possible.
The common endpoint can lie on one bounding ray and all the other
endpoints on the other. The degree assertion is for one test at a time.
-/
import FracDenom.BoardPosition

namespace FracDenom.Board
open PlanarEmbed SimpleGraph

variable {W : Type} {K J : SimpleGraph W} {p : W → Point} {a b : W} {X Y : ℝ}

def Clear (K : SimpleGraph W) (p : W → Point) (X Y : ℝ) : Prop :=
  ∀ u v, u = v ∨ K.Adj u v →
    ((p u).1 ≤ X ∧ (p v).1 ≤ X) ∨ ((p u).2 ≤ Y ∧ (p v).2 ≤ Y)

def View (p : W → Point) (X Y : ℝ) (a b : W) : Prop :=
  (p a).1 = X ∧ (p b).2 = Y ∧ X < (p b).1 ∧ Y < (p a).2

lemma Clear.nonedge (h : Clear K p X Y) (g : View p X Y a b) : ¬ K.Adj a b := by
  intro e
  rcases h a b (Or.inr e) with he | he
  · exact g.2.2.1.not_ge he.2
  · exact g.2.2.2.not_ge he.1

lemma View.interior {q : Point} (h : View p X Y a b) (m : q ∈ ClosedSeg (p a) (p b))
    (hx : q ≠ p a) (hy : q ≠ p b) : X < q.1 ∧ Y < q.2 := by
  have l : ax false (p a) < ax false (p b) := h.1.trans_lt h.2.2.1
  have t : ax true (p b) < ax true (p a) := h.2.1.trans_lt h.2.2.2
  rw [← h.1,← h.2.1]
  exact ⟨(strictly_between m hx hy l).1,
    (strictly_between (by rwa [closedSeg_symm]) hy hx t).1⟩

lemma Clear.outside {u v : W} {q : Point} (h : Clear K p X Y)
    (e : u = v ∨ K.Adj u v) (m : q ∈ ClosedSeg (p u) (p v)) (hq : X < q.1 ∧ Y < q.2) :
    False := by
  rcases h u v e with ⟨c,d⟩ | ⟨c,d⟩
  · exact hq.1.not_ge (segment_bounds (d := false)
      ⟨min_le_left (p u).1 (p v).1,c⟩ ⟨min_le_right _ _,d⟩ m).2
  · exact hq.2.not_ge (segment_bounds (d := true)
      ⟨min_le_left (p u).2 (p v).2,c⟩ ⟨min_le_right _ _,d⟩ m).2

/-- All the new edges have a common endpoint. -/
theorem Clear.fan (h : Clear K p X Y) (emb : IsStraightLineEmbedding K p)
    (hc : ∀ u v, J.Adj u v →
      (u = a ∧ View p X Y a v) ∨ (v = a ∧ View p X Y a u)) :
    IsStraightLineEmbedding (K ⊔ J) p := by
  have arc {u v : W} (e : J.Adj u v) {q : Point} (m : q ∈ ClosedSeg (p u) (p v))
      (hu : q ≠ p u) (hv : q ≠ p v) : X < q.1 ∧ Y < q.2 := by
    rcases hc _ _ e with ⟨rfl,g⟩ | ⟨rfl,g⟩
    · exact g.interior m hu hv
    · exact g.interior (by rwa [closedSeg_symm]) hv hu
  have both {u v x y : W} (e : J.Adj u v) (g : K.Adj x y)
      (l : u ≠ x) (r : u ≠ y) (s : v ≠ x) (t : v ≠ y) :
      Disjoint (ClosedSeg (p u) (p v)) (ClosedSeg (p x) (p y)) := by
    rw [Set.disjoint_left]
    intro q m m'
    have hu : q ≠ p u := fun e => emb.2.1 _ _ _ g l r (e ▸ m')
    have hv : q ≠ p v := fun e => emb.2.1 _ _ _ g s t (e ▸ m')
    exact h.outside (Or.inr g) m' (arc e m hu hv)
  refine ⟨emb.1,?_,?_⟩
  · rintro u v w (e | e) hw hv
    · exact emb.2.1 _ _ _ e hw hv
    intro m
    exact h.outside (u := w) (Or.inl rfl)
      ⟨0,le_rfl,zero_le_one,by simp [segPoint]⟩ (arc e m (emb.1.ne hw) (emb.1.ne hv))
  · rintro u v x y (e | e) (g | g) l r s t
    · exact emb.2.2 _ _ _ _ e g l r s t
    · exact (both g e l.symm s.symm r.symm t.symm).symm
    · exact both e g l r s t
    · rcases hc _ _ e with ⟨eu,_⟩ | ⟨ev,_⟩ <;> rcases hc _ _ g with ⟨ex,_⟩ | ⟨ey,_⟩
      · exact (l (eu.trans ex.symm)).elim
      · exact (r (eu.trans ey.symm)).elim
      · exact (s (ev.trans ex.symm)).elim
      · exact (t (ev.trans ey.symm)).elim

lemma Clear.single (h : Clear K p X Y) (emb : IsStraightLineEmbedding K p)
    (g : View p X Y a b) : IsStraightLineEmbedding (K ⊔ edge a b) p := by
  apply h.fan (a := a) emb
  intro u v e
  rcases ((edge_adj ..).mp e).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,g⟩
  · exact Or.inr ⟨rfl,g⟩

theorem test_degree [Finite W] (hd : DegLE K 4)
    (ha : (K.neighborSet a).ncard ≤ 3) (hb : (K.neighborSet b).ncard ≤ 3) :
    DegLE (K ⊔ edge a b) 4 := by
  classical
  intro x
  by_cases hx : x = a ∨ x = b
  · have deg : (K.neighborSet x).ncard ≤ 3 := hx.elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb)
    have sub : (K ⊔ edge a b).neighborSet x ⊆ K.neighborSet x ∪ {if x = a then b else a} := by
      rintro y (e | e)
      · exact Or.inl e
      right
      rcases (edge_adj ..).mp e with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,h⟩
      · simp
      · simp [h]
    refine (Set.ncard_le_ncard sub).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_singleton]
    exact Nat.add_le_add_right deg 1
  · refine (Set.ncard_le_ncard ?_).trans (hd x)
    rintro y (e | e)
    · exact e
    · exact (hx (((edge_adj ..).mp e).1.imp And.left And.left)).elim

end FracDenom.Board
