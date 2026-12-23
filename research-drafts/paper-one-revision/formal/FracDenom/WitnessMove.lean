/-
Two marks can be moved out of one pile while keeping two other piles occupied.
-/
import FracDenom.WitnessDifference

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


omit [Fintype I] in
theorem pile_flip (A : X → Option I) (f : Frame X I) (S : Finset X) (i j : I) :
    pile A (flip f S i j) i = (pile A f i \ S) ∪ (pile A f j ∩ S) := by
  ext x
  by_cases hx : x ∈ S <;> simp [pile,row,flip,turn_apply,hx]

omit [Fintype I] in
theorem pile_fixed (A : X → Option I) (f : Frame X I) (S : Finset X) (h : k ≠ i) (g : k ≠ j) :
    pile A (flip f S i j) k = pile A f k := by
  unfold pile
  rw [flip_fix _ _ h g]

theorem Low.move (p : Low L W m f) (e : marks W f = A)
    (a : (pile A f i).Nonempty) (b : (pile A f j).Nonempty) (h : i ≠ j)
    (u : k ≠ i) (v : k ≠ j) (d : 1 < (pile A f k).card) :
    ∃ g, Low L W m g ∧ marks W g = A ∧ (pile A g i).Nonempty ∧ (pile A g j).Nonempty ∧
      (pile A g k).card < (pile A f k).card := by
  subst A
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp d
  have sp : Spread (marks W f) f := ⟨i,j,h,a,b⟩
  have q := p.pair sp u hxy hx (.inl hy)
  refine ⟨_,q,p.stamp q,⟨x,?_⟩,?_,?_⟩
  · simpa [pile,row,flip,turn_apply] using hx
  · rw [pile_fixed _ _ _ v.symm h.symm]
    exact b
  rw [pile_flip]
  have hd : Disjoint (pile (marks W f) f i) {x,y} :=
    (piles_disjoint _ _ u.symm).mono_right (by
      intro z hz
      rcases mem_insert.mp hz with rfl|hz
      · exact hx
      exact (mem_singleton.mp hz).symm ▸ hy)
  rw [disjoint_iff_inter_eq_empty.mp hd,union_empty]
  exact card_lt_card ⟨sdiff_subset,fun hh => (mem_sdiff.mp (hh hx)).2 (by simp)⟩

end FracDenom.Witness
