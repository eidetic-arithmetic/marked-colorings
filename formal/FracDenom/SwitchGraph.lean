/-
Attach the switch to any vertex y. This is a one-vertex sum, with
two incident edges at y and two at the new output.
-/
import FracDenom.SwitchTile
import FracDenom.BoardSight

open Finset SimpleGraph
namespace FracDenom.Switch

abbrev Vertex (V : Type) := V ⊕ Fin 10
variable {V : Type} {G : SimpleGraph V} {a y : V} {on : Bool}

def pin (y : V) : Node → Vertex V
  | none => .inl y
  | some i => .inr i

lemma pin_inj (y : V) : Function.Injective (pin y) := by
  rintro (_|i) (_|j) h <;> simp_all [pin]

abbrev mark : Vertex V := .inr 3
abbrev left : Vertex V := .inr 1
abbrev right : Vertex V := .inr 9

def graph (G : SimpleGraph V) (y : V) (on : Bool) : SimpleGraph (Vertex V) where
  Adj x z := (∃ i j, G.Adj i j ∧ x = .inl i ∧ z = .inl j) ∨
    ∃ i j, (tile on).Adj i j ∧ x = pin y i ∧ z = pin y j
  symm := ⟨by
    rintro x z (⟨i,j,h,rfl,rfl⟩|⟨i,j,h,rfl,rfl⟩)
    · exact .inl ⟨j,i,h.symm,rfl,rfl⟩
    · exact .inr ⟨j,i,h.symm,rfl,rfl⟩⟩
  loopless := ⟨by
    rintro x (⟨i,j,h,rfl,e⟩|⟨i,j,h,rfl,e⟩)
    · exact h.ne (Sum.inl.inj e)
    · exact h.ne (pin_inj y e)⟩

def old (G : SimpleGraph V) (y : V) (on : Bool) : G →g graph G y on :=
  ⟨Sum.inl,fun {i j} h => Or.inl ⟨i,j,h,rfl,rfl⟩⟩

def localMap (G : SimpleGraph V) (y : V) (on : Bool) : tile on →g graph G y on :=
  ⟨pin y,fun {i j} h => Or.inr ⟨i,j,h,rfl,rfl⟩⟩

theorem update (G : SimpleGraph V) (y : V) :
    graph G y true = graph G y false ⊔ edge left right := by
  apply le_antisymm
  · rintro x z (h|⟨i,j,h,rfl,rfl⟩)
    · exact .inl (.inl h)
    rcases h with h|h
    · exact .inl (.inr ⟨i,j,h,rfl,rfl⟩)
    rcases (edge_adj ..).mp h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact .inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,(pin_inj y).ne h.ne⟩)
    · exact .inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,(pin_inj y).ne h.ne⟩)
  · rintro x z ((h|⟨i,j,h,rfl,rfl⟩)|h)
    · exact .inl h
    · exact .inr ⟨i,j,.inl h,rfl,rfl⟩
    rcases (edge_adj ..).mp h with ⟨⟨rfl,rfl⟩|⟨rfl,rfl⟩,_⟩
    · exact .inr ⟨u,v,.inr ((edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩),rfl,rfl⟩
    · exact .inr ⟨v,u,.inr ((edge_adj ..).mpr ⟨.inr ⟨rfl,rfl⟩,by decide⟩),rfl,rfl⟩

lemma switch_absent : ¬ (graph G y false).Adj left right := by
  rintro (⟨i,j,_,h,_⟩|⟨i,j,h,e,f⟩)
  · cases h
  have h1 : u = i := pin_inj y e
  have h2 : v = j := pin_inj y f
  subst i j
  exact missing h

lemma probe_absent (hne : a ≠ y) : ¬ (graph G y on).Adj (.inl a) mark := by
  rintro (⟨i,j,_,_,h⟩|⟨i,j,_,e,_⟩)
  · cases h
  cases i
  · exact hne (Sum.inl.inj e)
  · cases e

theorem connected (h : G.Connected) : (graph G y on).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨.inl y,?_⟩
  rintro (x|i)
  · exact (h y x).map (old G y on)
  · exact (reachable on (some i)).map (localMap G y on)

theorem triangles (ht : ∀ x, TriangleAt G x) : ∀ z, TriangleAt (graph G y on) z := by
  rintro (x|i)
  · obtain ⟨p,q,h1,h2,h3⟩ := ht x
    let e := old G y on
    exact ⟨_,_,e.map_adj h1,e.map_adj h2,e.map_adj h3⟩
  · obtain ⟨p,q,h1,h2,h3⟩ := tile_triangle on (some i)
    let e := localMap G y on
    exact ⟨_,_,e.map_adj h1,e.map_adj h2,e.map_adj h3⟩

variable [Finite V]

omit [Finite V] in
lemma new_degree (G : SimpleGraph V) (y : V) (on : Bool) (i : Fin 10) :
    ((graph G y on).neighborSet (.inr i)).ncard ≤
      if (some i : Node) = none ∨ some i = out then 2 else 4 := by
  have he : (graph G y on).neighborSet (.inr i) ⊆ pin y '' ((tile on).neighborSet (some i)) := by
    rintro z (⟨p,q,_,e,_⟩|⟨p,q,h,e,rfl⟩)
    · cases e
    have hp : some i = p := pin_inj y e
    exact ⟨q,hp.symm ▸ h,rfl⟩
  exact (Set.ncard_le_ncard he).trans
    ((Set.ncard_image_le (Set.toFinite _)).trans (tile_degree _ _))

lemma old_degree (G : SimpleGraph V) (on : Bool) (hne : a ≠ y) :
    ((graph G y on).neighborSet (.inl a)).ncard ≤ (G.neighborSet a).ncard := by
  have he : (graph G y on).neighborSet (.inl a) ⊆ Sum.inl '' G.neighborSet a := by
    rintro z (⟨p,q,h,e,rfl⟩|⟨(_|i),q,h,e,rfl⟩)
    · exact ⟨q,(Sum.inl.inj e).symm ▸ h,rfl⟩
    · exact (hne (Sum.inl.inj e)).elim
    · cases e
  exact (Set.ncard_le_ncard he).trans (Set.ncard_image_le (Set.toFinite _))

theorem degree (hg : DegLE G 4) (hy : (G.neighborSet y).ncard ≤ 2) :
    DegLE (graph G y on) 4 := by
  rintro (x|i)
  · by_cases h : x = y
    · subst x
      have he : (graph G y on).neighborSet (.inl y) ⊆ Sum.inl '' G.neighborSet y ∪
          pin y '' ((tile on).neighborSet none) := by
        rintro z (⟨p,q,g,e,rfl⟩|⟨p,q,g,e,rfl⟩)
        · exact .inl ⟨q,(Sum.inl.inj e).symm ▸ g,rfl⟩
        · have hp : none = p := pin_inj y e
          exact .inr ⟨q,hp.symm ▸ g,rfl⟩
      have hd : ((tile on).neighborSet none).ncard ≤ 2 := by simpa using tile_degree on none
      exact (Set.ncard_le_ncard he).trans ((Set.ncard_union_le _ _).trans
        (Nat.add_le_add ((Set.ncard_image_le (Set.toFinite _)).trans hy)
          ((Set.ncard_image_le (Set.toFinite _)).trans hd)))
    exact (old_degree G on h).trans (hg _)
  · exact (new_degree G y on i).trans (by split <;> decide)

theorem joined (hg : DegLE G 4) (ha : (G.neighborSet a).ncard ≤ 3)
    (hy : (G.neighborSet y).ncard ≤ 2) (hne : a ≠ y) :
    DegLE (graph G y on ⊔ edge (.inl a) mark) 4 := by
  apply Board.test_degree (degree hg hy) ((old_degree G on hne).trans ha)
  exact (new_degree G y on 3).trans (by decide)

end FracDenom.Switch
