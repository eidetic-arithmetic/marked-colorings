/-
Order and treewidth of the restricted array. The bags of the path are
two consecutive groups of columns, independent of the selected edges.
-/
import FracDenom.Lane
import FracDenom.Strip

open SimpleGraph
namespace FracDenom.Board.Lane

abbrev Vertex (n w : ℕ) := Site n w × Tile.Pin

variable {n w : ℕ} {u v : Site n w}

def group (x : Vertex n w) := (col x.1).1.val

lemma next (e : (layout n w).Next false u v) :
    (col v).1.val ≤ (col u).1.val+1 := by
  by_contra! h
  let z : Label n w := (⟨(col u).1.val + 1, h.trans (col v).1.isLt⟩,0)
  have hl : rank (col u) < rank z := lt (Nat.lt_succ_self _)
  have hh : rank z < rank (col v) := lt h
  have hr : row u = row v := (numbering n w).height_injective e.same
  obtain ⟨a,ha,hb⟩ := convex u v z hr hl.le hh.le
  refine e.gap a ?_ ?_ ?_
  · exact congrArg (numbering n w).height hb
  · change rank (col u) < rank (col a)
    rwa [ha]
  · change rank (col a) < rank (col v)
    rwa [ha]

theorem linked {x y : Vertex n w} (e : (layout n w).Out x y) :
    group x ≤ group y ∧ group y ≤ group x + 1 := by
  obtain ⟨d,_,h,-⟩ := e
  cases d
  · exact ⟨level (x := col x.1) (y := col y.1) h.lt.le,next h⟩
  · have he : col x.1 = col y.1 := inj h.same
    simp [group,he]

abbrev Code (w : ℕ) := Fin 3 × Fin (w+1) × Fin (w+1) × Tile.Pin

def span (w : ℕ) := 492*(w+1)^2

lemma span_card (w : ℕ) : Fintype.card (Code w) = span w := by
  simp only [Code,Tile.Pin,Fintype.card_prod,Fintype.card_fin,span]
  ring

def kind (a : Site n w) : Fin 3 :=
  if (row a).1.val = n then 2 else if (row a).1.val = (col a).1.val then 0 else 1

def code (x : Vertex n w) : Code w := (kind x.1,(row x.1).2,(col x.1).2,x.2)

lemma recover (x y : Vertex n w) (h : group x = group y) (e : code x = code y) : x = y := by
  simp only [code,Prod.mk.injEq] at e
  obtain ⟨ek,hr,hc,hp⟩ := e
  have ex : Allowed (row x.1) (col x.1) := x.1.property
  have ey : Allowed (row y.1) (col y.1) := y.1.property
  have hx : (col x.1).1.val ≤ (row x.1).1.val := level x.1.val.property
  have hy : (col y.1).1.val ≤ (row y.1).1.val := level y.1.val.property
  unfold group at h
  refine Prod.ext (Subtype.ext ((numbering n w).site_ext (Prod.ext (Fin.ext ?_) hr)
    (Prod.ext (Fin.ext h) hc))) hp
  change (row x.1).1.val = (row y.1).1.val
  unfold kind at ek
  unfold Allowed at ex ey
  split_ifs at ek <;> omega

theorem order (n w : ℕ) :
    Fintype.card (Vertex n w) ≤ (n+1)*span w := by
  let f : Vertex n w → Fin (n+1) × Code w := fun x => ((col x.1).1,code x)
  have hf : Function.Injective f := fun x y e =>
    recover x y (congrArg (fun z : Fin (n+1) × Code w => z.1.val) e) (congrArg Prod.snd e)
  have he := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod (α := Fin (n+1)),Fintype.card_fin,span_card] at he
  exact he

def strip (G : SimpleGraph (Label n w)) : Strip ((tracks n w).network G) (n+1) (span w) where
  col := group
  small x := (col x.1).1.isLt
  size j := (Strip.fibers group code recover j).trans_eq (span_card w)
  edge := by
    intro x y e
    rcases e with l|a|a
    · unfold group; rw [l.1]; exact Nat.le_succ _
    · exact (linked a).1.trans (Nat.le_succ _)
    · exact (linked a).2

theorem width (G : SimpleGraph (Label n w)) :
    TreewidthLE ((tracks n w).network G) (2*span w-1) := (strip G).width (Nat.succ_pos _)

end FracDenom.Board.Lane
