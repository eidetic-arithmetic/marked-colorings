/-
All terminal tests use the same exterior quadrant of the same host.
This also works when some or all of the internal matching is present.
-/
import FracDenom.BoardSwitches
import FracDenom.BoardSight

namespace FracDenom.Board
open Tile SimpleGraph PlanarEmbed

namespace Layout

lemma Out.parallel {S : Type} {A : Layout S} {x y : S × Pin} (h : A.Out x y) :
    (A.position x).1 = (A.position y).1 ∨ (A.position x).2 = (A.position y).2 := by
  obtain ⟨d,i,k,hx,hy⟩ := h
  have e : ax (!d) (A.position x) = ax (!d) (A.position y) := by
    rw [A.coord,A.coord,hx,hy,(port d true i).2,(port d false i).2,centered k.same]
  cases d
  · exact Or.inr e
  · exact Or.inl e

end Layout

namespace Numbering
variable {U : Type} (R : Numbering U)

def ceiling : ℝ := 3000 * (R.num R.last : ℝ) + 1000

private lemma corner (w : R.Site) :
    R.layout.center false w = 0 ∨ R.layout.center true w + 1000 ≤ R.ceiling := by
  by_cases h : R.num (R.row w) = 0
  · left
    have he : R.num (R.col w) = 0 := Nat.eq_zero_of_le_zero
      (le_trans (show R.num (R.col w) ≤ R.num (R.row w) from w.property) h.le)
    change 3000 * (R.num (R.col w) : ℝ) = 0
    simp [he]
  · right
    change 3000 * (R.height (R.row w) : ℝ) + 1000 ≤ _
    rw [height, ite_eq_right h, ceiling]
    gcongr
    exact R.high _

private lemma local_clear (x y : R.Vertex) (h : x.1 = y.1) :
    ((R.layout.position x).1 ≤ 1000 ∧ (R.layout.position y).1 ≤ 1000) ∨
    ((R.layout.position x).2 ≤ R.ceiling ∧ (R.layout.position y).2 ≤ R.ceiling) := by
  rcases R.corner x.1 with a | a
  · have l := (R.layout.boxed x false).2
    have r := (R.layout.boxed y false).2
    rw [← h] at r
    rw [a,zero_add] at l r
    exact Or.inl ⟨l,r⟩
  · have r := (R.layout.boxed y true).2
    rw [← h] at r
    exact Or.inr ⟨(R.layout.boxed x true).2.trans a,r.trans a⟩

theorem clear (G : SimpleGraph U) :
    Clear (R.tracks.network G) R.layout.position 1000 R.ceiling := by
  intro x y h
  rcases h with rfl | h | h
  · exact R.local_clear x x rfl
  · exact R.local_clear x y h.1
  have hp : (R.layout.position x).1 = (R.layout.position y).1 ∨
      (R.layout.position x).2 = (R.layout.position y).2 := by
    rcases h with h | h
    · exact h.parallel
    · exact h.parallel.imp Eq.symm Eq.symm
  have a := R.local_clear x x rfl
  have b := R.local_clear y y rfl
  grind

lemma first_tip : R.tracks.tip R.first = (R.diag R.first,pin false true 0) := by
  change (R.preferred _,pin (R.direction _) true 0) = _
  simp [preferred,direction,R.low]

lemma other_tip {x : U} (hx : x ≠ R.first) :
    R.tracks.tip x = (R.top x,pin true true 0) := by
  have h : R.num x ≠ 0 := fun e => hx (R.inj (e.trans R.low.symm))
  change (R.preferred _,pin (R.direction _) true 0) = _
  simp [preferred,direction,h,bne_iff_ne.mpr h]

lemma view {x : U} (hx : x ≠ R.first) :
    View R.layout.position 1000 R.ceiling (R.tracks.tip R.first) (R.tracks.tip x) := by
  rw [R.first_tip,R.other_tip hx]
  have a : R.num x ≠ 0 := fun e => hx (R.inj (e.trans R.low.symm))
  have ha : R.num R.last ≠ 0 := by have := R.high x; omega
  have h1 : R.layout.center false (R.diag R.first) = 0 := by
    change 3000 * (R.num R.first : ℝ) = 0
    simp [R.low]
  have h2 : R.layout.center true (R.top x) + 1000 = R.ceiling := by
    change 3000 * (R.height R.last : ℝ) + 1000 = _
    rw [height,ite_eq_right ha]
    rfl
  have h3 : R.layout.center false (R.diag R.first) + 2000 <
      R.layout.center false (R.top x) :=
    Layout.center_lt (show R.num R.first < R.num x by rw [R.low]; omega)
  have h4 : R.layout.center true (R.top x) + 2000 <
      R.layout.center true (R.diag R.first) :=
    Layout.center_lt (show R.height R.last < R.height R.first by
      rw [height,ite_eq_right ha,height,ite_eq_left R.low]; omega)
  have off : (offset 0 : ℝ) = -380 := by change ((-380 : ℤ) : ℝ) = _; norm_num
  refine ⟨(R.layout.head_coord false _ _).trans (by rw [h1,zero_add]),
    (R.layout.head_coord true _ _).trans h2,?_,?_⟩
  · change _ < ax (!true) _
    rw [R.layout.offset_coord, Bool.not_true, off]
    linarith
  · change _ < ax (!false) _
    rw [R.layout.offset_coord, Bool.not_false, off]
    linarith

/-- Planarity for all spokes, with a fixed drawing. -/
theorem fan (G : SimpleGraph U) (J : SimpleGraph R.Vertex)
    (hJ : ∀ u v, J.Adj u v → ∃ x, x ≠ R.first ∧
      ((u = R.tracks.tip R.first ∧ v = R.tracks.tip x) ∨
       (v = R.tracks.tip R.first ∧ u = R.tracks.tip x))) :
    IsStraightLineEmbedding (R.tracks.network G ⊔ J) R.layout.position := by
  apply (R.clear G).fan (a := R.tracks.tip R.first) (R.all_planar G)
  intro u v e
  obtain ⟨x,hx,⟨h,rfl⟩|⟨h,rfl⟩⟩ := hJ _ _ e
  · exact Or.inl ⟨h,R.view hx⟩
  · exact Or.inr ⟨h,R.view hx⟩

theorem spoke [Finite U] (G : SimpleGraph U) {x : U} (hx : x ≠ R.first) :
    let K := R.tracks.network G
    let u := R.tracks.tip R.first
    let v := R.tracks.tip x
    ¬ K.Adj u v ∧ IsStraightLineEmbedding (K ⊔ edge u v) R.layout.position ∧
      DegLE (K ⊔ edge u v) 4 :=
  ⟨(R.clear G).nonedge (R.view hx),(R.clear G).single (R.all_planar G) (R.view hx),
    test_degree (R.tracks.degree G) (R.tracks.tip_degree _ _) (R.tracks.tip_degree _ _)⟩

end Numbering
end FracDenom.Board
