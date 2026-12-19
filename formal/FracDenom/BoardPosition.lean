/-
Translate the square drawings into place. Each point in an open edge
is in the corresponding box or one of the gaps.
-/
import FracDenom.BoardGaps

namespace FracDenom.Board
open PlanarEmbed Tile

lemma add_segment {q a b t : Point} :
    q ∈ ClosedSeg (t + a) (t + b) ↔ q - t ∈ ClosedSeg a b := by
  constructor
  · rintro ⟨s,h0,h1,rfl⟩
    refine ⟨s,h0,h1,?_⟩
    ext <;> simp [segPoint] <;> ring
  · rintro ⟨s,h0,h1,h⟩
    refine ⟨s,h0,h1,?_⟩
    rw [sub_eq_iff_eq_add.mp h]
    ext <;> simp [segPoint] <;> ring

namespace Layout
variable {S : Type} (A : Layout S)

def shift (w : S) : Point := (A.center false w, A.center true w)

def position (x : S × Pin) : Point := A.shift x.1 + pos x.2

lemma coord (d : Bool) (x : S × Pin) :
    ax d (A.position x) = A.center d x.1 + ((ax d (coords x.2) : ℤ) : ℝ) := by
  cases d <;> rfl

lemma head_coord (d : Bool) (u : S) (i : Fin 2) :
    ax d (A.position (u,pin d true i)) = A.center d u + 1000 := by
  simp [coord, (port d true i).1]

lemma tail_coord (d : Bool) (u : S) (i : Fin 2) :
    ax d (A.position (u,pin d false i)) = A.center d u - 1000 := by
  simp [coord, (port d false i).1, sub_eq_add_neg]

lemma offset_coord (d b : Bool) (u : S) (i : Fin 2) :
    ax (!d) (A.position (u,pin d b i)) = A.center (!d) u + (offset i : ℝ) := by
  simp [coord, (port d b i).2]

lemma boxed (x : S × Pin) : A.InBox x.1 (A.position x) := by
  intro d
  obtain ⟨a,b⟩ := inside d x.2
  have ha : (-1000 : ℝ) ≤ ((ax d (coords x.2) : ℤ) : ℝ) := by exact_mod_cast a
  have hb : ((ax d (coords x.2) : ℤ) : ℝ) ≤ 1000 := by exact_mod_cast b
  unfold InBand
  rw [coord]
  constructor <;> linarith

theorem injective : Function.Injective A.position := by
  rintro ⟨u,p⟩ ⟨v,r⟩ h
  have hb := A.boxed (u,p)
  rw [h] at hb
  have e : u = v := hb.unique (A.boxed (v,r))
  subst v
  exact Prod.ext rfl ((embedded .free).1 (add_left_cancel h))

def Runs (x y : S × Pin) (q : Point) : Prop :=
  ∃ d i, A.Gap d x.1 y.1 i q ∧ x.2 = pin d true i ∧ y.2 = pin d false i

variable {A} {x y z w : S × Pin} {q : Point} {o : S → Op}

lemma Runs.common (h : A.Runs x y q) (g : A.Runs z w q) : x = z := by
  obtain ⟨d,i,a,hx,_⟩ := h
  obtain ⟨e,j,b,hz,_⟩ := g
  obtain ⟨rfl,h',_,rfl⟩ := a.unique b
  exact Prod.ext h' (hx.trans hz.symm)

lemma Runs.outside {u : S} (h : A.Runs x y q) (g : A.InBox u q) : False :=
  let ⟨_,_,a,_⟩ := h
  a.outside g

lemma Out.runs (h : A.Out x y)
    (m : q ∈ ClosedSeg (A.position x) (A.position y))
    (hx : q ≠ A.position x) (hy : q ≠ A.position y) : A.Runs x y q := by
  obtain ⟨d,i,h,hx',hy'⟩ := h
  refine ⟨d,i,?_,hx',hy'⟩
  have px : ax d (A.position x) = A.center d x.1 + 1000 := by
    simpa only [← hx',Prod.mk.eta] using A.head_coord d x.1 i
  have py : ax d (A.position y) = A.center d y.1 - 1000 := by
    simpa only [← hy',Prod.mk.eta] using A.tail_coord d y.1 i
  have tx : ax (!d) (A.position x) = A.center (!d) x.1 + (offset i : ℝ) := by
    simpa only [← hx',Prod.mk.eta] using A.offset_coord d true x.1 i
  have ty : ax (!d) (A.position y) = A.center (!d) x.1 + (offset i : ℝ) := by
    simpa only [← hy',Prod.mk.eta,← centered h.same] using A.offset_coord d false y.1 i
  have lt : ax d (A.position x) < ax d (A.position y) := by
    rw [px,py]
    linarith [center_lt h.lt]
  have b := strictly_between m hx hy lt
  rw [px,py] at b
  have side := segment_bounds ⟨tx.ge,tx.le⟩ ⟨ty.ge,ty.le⟩ m
  exact ⟨h,b.1,b.2,side.2.antisymm side.1⟩

lemma Local.box (h : Local o x y)
    (m : q ∈ ClosedSeg (A.position x) (A.position y)) : A.InBox x.1 q := by
  intro d
  have b := A.boxed y d
  rw [← h.1] at b
  exact segment_bounds (A.boxed x d) b m

lemma Local.segment (h : Local o x y)
    (m : q ∈ ClosedSeg (A.position x) (A.position y)) :
    q - A.shift x.1 ∈ ClosedSeg (pos x.2) (pos y.2) := by
  apply add_segment.mp
  unfold position at m
  rwa [← h.1] at m

lemma Local.avoid (h : Local o x y) (hx : w ≠ x) (hy : w ≠ y) :
    A.position w ∉ ClosedSeg (A.position x) (A.position y) := by
  intro m
  have hw := (A.boxed w).unique (h.box m)
  have hm := h.segment m
  unfold position at hm
  rw [hw, add_comm, add_sub_cancel_right] at hm
  exact (embedded (o x.1)).2.1 _ _ _ h.2 (fun e => hx (Prod.ext hw e))
    (fun e => hy (Prod.ext (hw.trans h.1) e)) hm

lemma Local.disjoint (h : Local o x y) (g : Local o z w)
    (a : x ≠ z) (b : x ≠ w) (c : y ≠ z) (d : y ≠ w)
    (m : q ∈ ClosedSeg (A.position x) (A.position y))
    (m' : q ∈ ClosedSeg (A.position z) (A.position w)) : False := by
  have hx := (h.box m).unique (g.box m')
  have ge := g.2
  have hm := g.segment m'
  rw [← hx] at ge hm
  apply Set.disjoint_left.mp ((embedded (o x.1)).2.2 _ _ _ _ h.2 ge
    (fun e => a (Prod.ext hx e)) (fun e => b (Prod.ext (hx.trans g.1) e))
    (fun e => c (Prod.ext (h.1.symm.trans hx) e))
    (fun e => d (Prod.ext (h.1.symm.trans (hx.trans g.1)) e))) (h.segment m) hm

lemma classify (h : (A.graph o).Adj x y)
    (m : q ∈ ClosedSeg (A.position x) (A.position y))
    (hx : q ≠ A.position x) (hy : q ≠ A.position y) :
    Local o x y ∨ A.Runs x y q ∨ A.Runs y x q := by
  rcases h with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl (h.runs m hx hy))
  · exact Or.inr (Or.inr (h.runs (by rwa [closedSeg_symm]) hy hx))

lemma avoid (h : (A.graph o).Adj x y) (hx : w ≠ x) (hy : w ≠ y) :
    A.position w ∉ ClosedSeg (A.position x) (A.position y) := by
  intro hw
  rcases classify h hw (A.injective.ne hx) (A.injective.ne hy) with h' | r | r
  · exact h'.avoid hx hy hw
  · exact r.outside (A.boxed w)
  · exact r.outside (A.boxed w)

/-- The drawing is valid for every choice of the local operations. -/
theorem embedded (A : Layout S) (o : S → Op) :
    IsStraightLineEmbedding (A.graph o) A.position := by
  refine ⟨A.injective, fun _ _ _ h hx hy => avoid h hx hy, ?_⟩
  intro x y z w h g a b c d
  rw [Set.disjoint_left]
  intro q m m'
  have hx : q ≠ A.position x := fun e => avoid g a b (e ▸ m')
  have hy : q ≠ A.position y := fun e => avoid g c d (e ▸ m')
  have hz : q ≠ A.position z := fun e => avoid h a.symm c.symm (e ▸ m)
  have hw : q ≠ A.position w := fun e => avoid h b.symm d.symm (e ▸ m)
  rcases classify h m hx hy with h' | r | r <;> rcases classify g m' hz hw with g' | t | t
  · exact h'.disjoint g' a b c d m m'
  · exact t.outside (h'.box m)
  · exact t.outside (h'.box m)
  · exact r.outside (g'.box m')
  · exact a (r.common t)
  · exact b (r.common t)
  · exact r.outside (g'.box m')
  · exact c (r.common t)
  · exact d (r.common t)

theorem planar (A : Layout S) (o : S → Op) : IsPlanar (A.graph o) :=
  ⟨A.position, A.embedded o⟩

end Layout
end FracDenom.Board
