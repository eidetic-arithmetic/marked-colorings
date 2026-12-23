/-
If the three weights fail to add, each parametrization gives a center with three lines.
-/
import FracDenom.BlocksLines

open Finset SimpleGraph
namespace FracDenom.Blocks


open Median
variable {I Ω : Type} [Fintype I] [Fintype Ω] [DecidableEq I] [DecidableEq Ω]
variable {t d : ℕ} {F G : I → I → Finset Ω}
variable {W : I → I → I → Finset Ω}

theorem Square.spread (q : Square t d F) {i : I} (h : i ∉ q.exceptions)
    {a : Ω} (he : a ∈ F i i) (ha : a ∉ q.C i) (u : I) :
    ∃ k, k ≠ u ∧ a ∈ F i k := by
  rw [q.diag h] at he
  obtain ⟨k,hk,hne,-⟩ := q.skip u u
  refine ⟨k,hne,?_⟩
  rw [q.cross h hk]
  exact mem_union_left _ ((mem_union.mp he).resolve_right ha)

theorem Cube.lines (p : Cube t d W) (high : 3*d < Fintype.card I)
    (h : p.face.b + p.rot.face.b + p.rot.rot.face.b ≠ t) :
    ∃ i a, Lines W a i i i := by
  obtain ⟨i,hx,hy,hz⟩ := p.index high
  have hd := p.distinct hx hy
  have he := p.rot.distinct hy hz
  have hf : Disjoint (p.face.C i) (p.rot.rot.face.C i) :=
    (p.rot.rot.distinct hz hx).symm
  let B := p.face.C i ∪ p.rot.face.C i ∪ p.rot.rot.face.C i
  have hcard : B.card = p.face.b + p.rot.face.b + p.rot.rot.face.b := by
    unfold B
    rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hf,he⟩),card_union_of_disjoint hd,
      p.face.charge hx,p.rot.face.charge hy,p.rot.rot.face.charge hz]
  have hsub : B ⊆ W i i i := by
    apply union_subset
    · apply union_subset
      · rw [p.face.diag hx]
        exact subset_union_right
      rw [p.rot.face.diag hy]
      exact subset_union_right
    rw [p.rot.rot.face.diag hz]
    exact subset_union_right
  obtain ⟨a,ha,hb⟩ := not_subset.mp (show ¬ W i i i ⊆ B from fun hh => h (by
    rw [← hcard,Subset.antisymm hsub hh,p.size]))
  simp only [B,mem_union,not_or] at hb
  exact ⟨i,a,p.face.spread hx ha hb.1.1,p.rot.face.spread hy ha hb.1.2,
    p.rot.rot.face.spread hz ha hb.2⟩

theorem Cube.changed (p : Cube t d W) (high : 3*d < Fintype.card I)
    (h : p.face.b + p.rot.face.b + p.rot.rot.face.b ≠ t) (b c : Equiv.Perm I) :
    ∃ i a, Lines W a i (b i) (c i) := by
  obtain ⟨i,a,he⟩ := (p.map 1 b c).lines high (by
    rw [p.permute 1 b c,p.rotate_map 1 b c,p.rot.permute,
      show (p.map 1 b c).rot.rot.face.b = (p.rot.rot.map c 1 b).face.b from rfl,
      p.rot.rot.permute]
    exact h)
  exact ⟨i,a,Lines.of_perm (a₁ := 1) (a₂ := b) (a₃ := c) he⟩

end FracDenom.Blocks
