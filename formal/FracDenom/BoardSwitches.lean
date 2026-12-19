/-
The graph of physical tests is a matching. Activating one logical edge
adds exactly one specified edge and changes nothing else.
-/
import FracDenom.BoardTriangle
import FracDenom.BoardPosition

namespace FracDenom.Board
open SimpleGraph Tile

private lemma conflict_iff (a b : Pin) :
    (Tile.graph .conflict).Adj a b ↔ (Tile.graph .free).Adj a b ∨ (edge H V).Adj a b := by
  change (a ≠ b ∧ ((a,b) ∈ (H,V)::base ∨ (b,a) ∈ (H,V)::base)) ↔
    (a ≠ b ∧ ((a,b) ∈ base ∨ (b,a) ∈ base)) ∨ _
  rw [edge_adj]
  simp only [List.mem_cons, Prod.mk.injEq]
  tauto

lemma no_test : ¬ (Tile.graph .free).Adj H V := by decide +kernel

namespace Numbering
variable {U : Type} (R : Numbering U)

def gate (w : R.Site) : SimpleGraph R.Vertex := edge (w,H) (w,V)

theorem gate_adj (w : R.Site) (x y : R.Vertex) :
    (R.gate w).Adj x y ↔ x.1 = w ∧ y.1 = w ∧ (edge H V).Adj x.2 y.2 := by
  rw [gate,edge_adj,edge_adj]
  simp only [Prod.ext_iff]
  have : H ≠ V := by decide
  grind

def tests (G : SimpleGraph U) : SimpleGraph R.Vertex where
  Adj x y := ∃ w, G.Adj (R.row w) (R.col w) ∧ (R.gate w).Adj x y
  symm := ⟨by rintro _ _ ⟨w,h,e⟩; exact ⟨w,h,e.symm⟩⟩
  loopless := ⟨by rintro _ ⟨_,_,h⟩; exact h.ne rfl⟩

theorem tests_adj (G : SimpleGraph U) (x y : R.Vertex) :
    (R.tests G).Adj x y ↔ x.1 = y.1 ∧
      G.Adj (R.row x.1) (R.col x.1) ∧ (edge H V).Adj x.2 y.2 := by
  constructor
  · rintro ⟨w,e,h⟩
    obtain ⟨rfl,h,k⟩ := (R.gate_adj _ _ _).mp h
    exact ⟨h.symm,e,k⟩
  · rintro ⟨h,e,k⟩
    exact ⟨x.1,e,(R.gate_adj _ _ _).mpr ⟨rfl,h.symm,k⟩⟩

theorem matching (G : SimpleGraph U) : DegLE (R.tests G) 1 := by
  intro x
  have hs : ((R.tests G).neighborSet x).Subsingleton := by
    intro y hy z hz
    obtain ⟨h,_,he⟩ := (R.tests_adj _ _ _).mp hy
    obtain ⟨k,_,ke⟩ := (R.tests_adj _ _ _).mp hz
    refine Prod.ext (h.symm.trans k) ?_
    have a := ((edge_adj ..).mp he).1
    have b := ((edge_adj ..).mp ke).1
    have : H ≠ V := by decide
    grind
  let _ := hs.finite.fintype
  exact Set.ncard_le_one_iff_subsingleton.mpr hs

lemma program_site (G : SimpleGraph U) (w : R.Site) (a b : Pin) :
    (Tile.graph (R.tracks.mode G w)).Adj a b ↔
    (Tile.graph (R.tracks.mode ⊥ w)).Adj a b ∨
      (G.Adj (R.row w) (R.col w) ∧ (edge H V).Adj a b) := by
  by_cases h : R.row w = R.col w
  · have h' : R.tracks.label false w = R.tracks.label true w := h
    rw [(R.tracks.mode_tie G).mpr h',(R.tracks.mode_tie ⊥).mpr h',h]
    simp
  have h' : R.tracks.label false w ≠ R.tracks.label true w := h
  have e : R.tracks.mode ⊥ w = .free := by simp [Tracks.mode,h']
  rw [e]
  by_cases g : G.Adj (R.row w) (R.col w)
  · rw [(R.tracks.mode_conflict G).mpr g]
    simpa [g] using conflict_iff a b
  · have g' : ¬G.Adj (R.tracks.label false w) (R.tracks.label true w) := g
    simp [Tracks.mode,h',g',g]

theorem program (G : SimpleGraph U) :
    R.tracks.network G = R.tracks.network ⊥ ⊔ R.tests G := by
  ext x y
  rw [sup_adj,tests_adj]
  change (Layout.Local _ x y ∨ R.layout.Across x y) ↔ (Layout.Local _ x y ∨ R.layout.Across x y) ∨ _
  unfold Layout.Local
  rw [R.program_site G]
  tauto

lemma no_across_same (w : R.Site) (a b : Pin) :
    ¬ R.layout.Across (w,a) (w,b) := by
  rintro (⟨_,_,e,_⟩ | ⟨_,_,e,_⟩) <;> exact e.ne rfl

theorem read_edge (G : SimpleGraph U) (w : R.Site) :
    (R.tracks.network G).Adj (w,H) (w,V) ↔ G.Adj (R.row w) (R.col w) := by
  by_cases h : R.row w = R.col w
  · have he := (R.tracks.mode_tie G (w := w)).mpr h
    have hne : ¬ (Tile.graph .tie).Adj H V := by decide +kernel
    constructor
    · rintro (hl | hl)
      · have := hl.2
        change (Tile.graph (R.tracks.mode G w)).Adj H V at this
        rw [he] at this
        contradiction
      · exact (R.no_across_same _ _ _ hl).elim
    · rw [h]; simp
  have hf : R.tracks.mode ⊥ w = .free := by
    have h' : R.tracks.label false w ≠ R.tracks.label true w := h
    simp [Tracks.mode,h']
  rw [R.program G,sup_adj,R.tests_adj]
  have hne : ¬ (R.tracks.network ⊥).Adj (w,H) (w,V) := by
    rintro (hl | hl)
    · have := hl.2
      change (Tile.graph (R.tracks.mode ⊥ w)).Adj H V at this
      rw [hf] at this
      exact no_test this
    · exact R.no_across_same _ _ _ hl
  have e : (edge H V).Adj H V := (edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,by decide⟩
  simp [hne,e]

theorem tests_sup (G J : SimpleGraph U) :
    R.tests (G ⊔ J) = R.tests G ⊔ R.tests J := by
  ext x y
  simp only [tests_adj,sup_adj]
  tauto

theorem tests_edge (w : R.Site) (h : R.row w ≠ R.col w) :
    R.tests (edge (R.row w) (R.col w)) = R.gate w := by
  ext x y
  constructor
  · rintro ⟨z,e,g⟩
    have he := R.unordered_injective (a₁ := z) (a₂ := w)
      (Sym2.eq_iff.mpr ((edge_adj ..).mp e).1)
    exact he ▸ g
  · intro g
    exact ⟨w,(edge_adj ..).mpr ⟨.inl ⟨rfl,rfl⟩,h⟩,g⟩

theorem toggle (G : SimpleGraph U) (w : R.Site) (h : R.row w ≠ R.col w) :
    R.tracks.network (G ⊔ edge (R.row w) (R.col w)) = R.tracks.network G ⊔ R.gate w := by
  rw [program,tests_sup,tests_edge _ _ h,← sup_assoc,← R.program G]

theorem all_planar (G : SimpleGraph U) :
    PlanarEmbed.IsStraightLineEmbedding (R.tracks.network G) R.layout.position :=
  R.layout.embedded _

end Numbering
end FracDenom.Board
