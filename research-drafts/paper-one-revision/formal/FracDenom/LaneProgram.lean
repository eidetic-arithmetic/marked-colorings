/-
A fixed matching on the band. Distinct settings use the same base
graph, and every test edge is absent from that base.
-/
import FracDenom.LaneView
import FracDenom.BoardSwitches

open SimpleGraph
namespace FracDenom.Board.Lane
open Tile

variable {n w : ℕ}

def tests (G : SimpleGraph (Label n w)) : SimpleGraph (Vertex n w) :=
  ((numbering n w).tests G).comap includeV

theorem tests_adj (G : SimpleGraph (Label n w)) (x y : Vertex n w) :
    (tests G).Adj x y ↔ x.1 = y.1 ∧
      G.Adj (row x.1) (col x.1) ∧ (edge H V).Adj x.2 y.2 := by
  change ((numbering n w).tests G).Adj (includeV x) (includeV y) ↔ _
  rw [Numbering.tests_adj]
  exact and_congr (Subtype.ext_iff.symm) Iff.rfl

theorem matching (G : SimpleGraph (Label n w)) : DegLE (tests G) 1 := by
  intro x
  have hs : ((tests G).neighborSet x).Subsingleton := by
    intro y hy z hz
    obtain ⟨h,_,he⟩ := (tests_adj _ _ _).mp hy
    obtain ⟨k,_,ke⟩ := (tests_adj _ _ _).mp hz
    refine Prod.ext (h.symm.trans k) ?_
    have a := ((edge_adj ..).mp he).1
    have b := ((edge_adj ..).mp ke).1
    have : H ≠ V := by decide
    grind
  let _ := hs.finite.fintype
  exact Set.ncard_le_one_iff_subsingleton.mpr hs

theorem program (G : SimpleGraph (Label n w)) :
    (tracks n w).network G = (tracks n w).network ⊥ ⊔ tests G := by
  ext x y
  rw [sup_adj,tests_adj]
  change (Layout.Local _ x y ∨ (layout n w).Across x y) ↔
    (Layout.Local _ x y ∨ (layout n w).Across x y) ∨ _
  unfold Layout.Local
  have he : (Tile.graph ((tracks n w).mode G x.1)).Adj x.2 y.2 ↔
      (Tile.graph ((tracks n w).mode ⊥ x.1)).Adj x.2 y.2 ∨
        (G.Adj (row x.1) (col x.1) ∧ (edge H V).Adj x.2 y.2) :=
    (numbering n w).program_site G x.1.val x.2 y.2
  rw [he]
  tauto

noncomputable abbrev base (n w : ℕ) := (tracks n w).network ⊥
abbrev switches (n w : ℕ) := tests (⊤ : SimpleGraph (Label n w))

theorem setting (G : SimpleGraph (Label n w)) : tests G ≤ switches n w := by
  intro x y h
  obtain ⟨h,e,s⟩ := (tests_adj _ _ _).mp h
  exact (tests_adj _ _ _).mpr ⟨h,e.ne,s⟩

lemma base_absent (a : Site n w) : ¬ (base n w).Adj (a,H) (a,V) := by
  rintro (h|⟨_,_,e,_⟩|⟨_,_,e,_⟩)
  · have t : ((numbering n w).tracks.network ⊥).Adj (a.val,H) (a.val,V) :=
      Or.inl ⟨rfl,h.2⟩
    exact ((numbering n w).read_edge ⊥ a.val).mp t
  · exact e.ne rfl
  · exact e.ne rfl

theorem separate (n w : ℕ) : Disjoint (base n w) (switches n w) := by
  rw [disjoint_iff_inf_le]
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨h,e⟩
  obtain ⟨rfl,_,t⟩ := (tests_adj _ _ _).mp e
  rcases ((edge_adj ..).mp t).1 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (base_absent a h).elim
  · exact (base_absent a h.symm).elim

abbrev left (n w : ℕ) := (tracks n w).tip (first n w)
abbrev right (n w : ℕ) := (tracks n w).tip (last n w)

theorem full (hn : 0 < n) (w : ℕ) :
    let K := base n w ⊔ switches n w
    let x := left n w
    let y := right n w
    x ≠ y ∧ ¬ K.Adj x y ∧
      PlanarEmbed.IsStraightLineEmbedding (K ⊔ edge x y) (layout n w).position ∧
      DegLE (K ⊔ edge x y) 4 ∧ PathwidthLE (K ⊔ edge x y) (2*span w-1+1) := by
  have e : last n w ≠ first n w := by
    intro h
    exact hn.ne (congrArg (fun z : Label n w => z.1.val) h.symm)
  have he := spoke ⊤ e
  rw [program] at he
  exact ⟨fun eq => e ((tracks n w).tip_injective eq.symm),he⟩

end FracDenom.Board.Lane
