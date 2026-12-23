/-
Each link lies strictly in a gap between boxes except for its endpoints.
Closure excludes intersections of perpendicular gaps. The length of
a gap is unrestricted.
-/
import FracDenom.BoardLayout
import FracDenom.BoardDrawing

namespace FracDenom.Board
open PlanarEmbed Tile

abbrev Point := ℝ × ℝ

lemma axis_seg (d : Bool) (x y : Point) (t : ℝ) :
    ax d (segPoint x y t) = (1-t)*ax d x + t*ax d y := by cases d <;> rfl

lemma segment_bounds {a b : ℝ} {d : Bool} {x y q : Point}
    (hx : a ≤ ax d x ∧ ax d x ≤ b) (hy : a ≤ ax d y ∧ ax d y ≤ b)
    (h : q ∈ ClosedSeg x y) : a ≤ ax d q ∧ ax d q ≤ b := by
  obtain ⟨t,ht,h1,rfl⟩ := h
  rw [axis_seg]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx.1),
      mul_nonneg ht (sub_nonneg.mpr hy.1)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hx.2),
      mul_nonneg ht (sub_nonneg.mpr hy.2)]

lemma open_segment {x y q : Point} (h : q ∈ ClosedSeg x y) (hx : q ≠ x) (hy : q ≠ y) :
    ∃ t, 0 < t ∧ t < 1 ∧ q = segPoint x y t := by
  obtain ⟨t,ht,h1,rfl⟩ := h
  refine ⟨t,ht.lt_of_ne ?_,h1.lt_of_ne ?_,rfl⟩
  · rintro rfl; exact hx (by simp [segPoint])
  · rintro rfl; exact hy (by simp [segPoint])

lemma strictly_between {x y q : Point} {d : Bool}
    (h : q ∈ ClosedSeg x y) (hx : q ≠ x) (hy : q ≠ y) (hlt : ax d x < ax d y) :
    ax d x < ax d q ∧ ax d q < ax d y := by
  obtain ⟨t,ht,h1,rfl⟩ := open_segment h hx hy
  rw [axis_seg]
  constructor
  · nlinarith [mul_pos ht (sub_pos.mpr hlt)]
  · nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hlt)]

namespace Layout
variable {S : Type} (A : Layout S)

def center (d : Bool) (u : S) : ℝ := 3000 * (A.key d u : ℝ)

def InBand (d : Bool) (u : S) (q : Point) : Prop :=
  A.center d u - 1000 ≤ ax d q ∧ ax d q ≤ A.center d u + 1000

def InBox (u : S) (q : Point) : Prop := ∀ d, A.InBand d u q

structure Gap (d : Bool) (u v : S) (i : Fin 2) (q : Point) : Prop where
  next : A.Next d u v
  left : A.center d u + 1000 < ax d q
  right : ax d q < A.center d v - 1000
  side : ax (!d) q = A.center (!d) u + (offset i : ℝ)

variable {A} {u v x y : S} {d e : Bool} {i j : Fin 2} {q : Point}

lemma center_lt (h : A.key d u < A.key d v) : A.center d u + 2000 < A.center d v := by
  have hh : (A.key d u : ℝ) + 1 ≤ A.key d v := by exact_mod_cast h
  unfold center
  linarith

lemma center_le (h : A.key d u ≤ A.key d v) : A.center d u ≤ A.center d v := by
  unfold center
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)

lemma centered (h : A.key d u = A.key d v) : A.center d u = A.center d v :=
  (center_le h.le).antisymm (center_le h.ge)

lemma InBand.unique (h : A.InBand d u q) (g : A.InBand d v q) : A.key d u = A.key d v := by
  rcases lt_trichotomy (A.key d u) (A.key d v) with h' | h' | h'
  · linarith [h.2,g.1,center_lt h']
  · exact h'
  · linarith [h.1,g.2,center_lt h']

lemma InBox.unique (h : A.InBox u q) (g : A.InBox v q) : u = v :=
  A.inj false _ _ ((h false).unique (g false)) ((h true).unique (g true))

lemma Gap.band (h : A.Gap d u v i q) : A.InBand (!d) u q := by
  obtain ⟨l,r⟩ := offset_range i
  have a : (-380 : ℝ) ≤ (offset i : ℝ) := by exact_mod_cast l
  have b : (offset i : ℝ) ≤ 380 := by exact_mod_cast r
  unfold InBand
  rw [h.side]
  constructor <;> linarith

lemma Gap.brackets (h : A.Gap d u v i q) (g : A.InBand d x q) :
    A.key d u < A.key d x ∧ A.key d x < A.key d v := by
  constructor
  · by_contra! hl
    linarith [h.left,g.2,center_le hl]
  · by_contra! hl
    linarith [h.right,g.1,center_le hl]

lemma Gap.outside (h : A.Gap d u v i q) (g : A.InBox x q) : False :=
  h.next.gap x ((g _).unique h.band) (h.brackets (g _)).1 (h.brackets (g _)).2

lemma Gap.no_cross (h : A.Gap d u v i q) (g : A.Gap (!d) x y j q) : False := by
  have a := g.next.same
  have b := g.band
  rw [Bool.not_not] at a b
  obtain ⟨l,r⟩ := h.brackets b
  obtain ⟨l',r'⟩ := g.brackets h.band
  obtain ⟨w,hw,hw'⟩ := A.closed d u v x y h.next.same a l r l' r'
  exact h.next.gap w hw' (hw.symm ▸ l) (hw.symm ▸ r)

lemma Gap.same_start (h : A.Gap d u v i q) (g : A.Gap d x y j q) : u = x := by
  have hs := h.band.unique g.band
  have helper {a b c t : S} {r r' : Fin 2}
      (f : A.Gap d a b r q) (k : A.Gap d c t r' q) : A.key d c ≤ A.key d a := by
    by_contra! hl
    have hcb : A.key d c < A.key d b := by
      by_contra! hbc
      linarith [f.right,k.left,center_le hbc]
    exact f.next.gap c (k.band.unique f.band) hl hcb
  exact A.inj d u x ((helper g h).antisymm (helper h g)) hs

lemma Gap.unique (h : A.Gap d u v i q) (g : A.Gap e x y j q) :
    d = e ∧ u = x ∧ v = y ∧ i = j := by
  by_cases hd : e = d
  · subst e
    obtain rfl := h.same_start g
    have he : (offset i : ℝ) = offset j := add_left_cancel (h.side.symm.trans g.side)
    exact ⟨rfl,rfl,h.next.unique g.next,offset_inj (by exact_mod_cast he)⟩
  · have : e = !d := by cases d <;> cases e <;> simp_all
    subst e
    exact (h.no_cross g).elim

end Layout
end FracDenom.Board
