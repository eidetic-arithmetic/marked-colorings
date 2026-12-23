/-
When the active positions are in one row, each cut has that row's label or none.
-/
import FracDenom.WitnessPoints

open Finset SimpleGraph
namespace FracDenom.Witness


open scoped Classical
variable {X I : Type} [Fintype X] [Fintype I]
variable {W : Frame X I → ℕ} {L : (X → I) → ℕ} {m : ℕ} {f g : Frame X I}
variable {S T : Finset X} {i j k r s : I} {x y z : X} {a b : Option I}
variable {A : X → Option I} {v : X → I}


def Together (A : X → Option I) (f : Frame X I) := ∃ i, support A ⊆ pile A f i

def Spread (A : X → Option I) (f : Frame X I) :=
  ∃ i j, i ≠ j ∧ (pile A f i).Nonempty ∧ (pile A f j).Nonempty

theorem Rule.grouped (p : Rule L W m) (h : ¬Spread A f) : Together A f := by
  have : Nonempty I := Fintype.card_pos_iff.mp (lt_of_lt_of_le (by decide : 0<3) p.size)
  by_cases e : (support A).Nonempty
  · obtain ⟨x,hx⟩ := e
    obtain ⟨i,hi⟩ := in_pile f hx
    refine ⟨i,?_⟩
    intro y hy
    obtain ⟨j,hj⟩ := in_pile f hy
    by_cases hn : i=j
    · exact hn ▸ hj
    exact (h ⟨i,j,hn,⟨x,hi⟩,⟨y,hj⟩⟩).elim
  exact ⟨Classical.arbitrary I,fun x hx => (e ⟨x,hx⟩).elim⟩

theorem Low.dormant (p : Low L W m f) (h : ∀ x ∈ S, x ∉ support (marks W f)) :
    tag W f S = none := by
  induction S using Finset.induction_on with
  | empty => exact p.empty
  | @insert u U hu ih =>
    have e := h u (mem_insert_self ..)
    simp [marks] at e
    rw [← singleton_union]
    exact ((p.join (disjoint_singleton_left.mpr hu)).vacant e).symm.trans
      (ih fun x hx => h x (mem_insert_of_mem hx))

theorem Low.monochrome (p : Low L W m f)
    (c : support (marks W f) ⊆ pile (marks W f) f i) (S : Finset X) :
    tag W f S = none ∨ tag W f S = some i := by
  induction S using Finset.induction_on with
  | empty => exact Or.inl p.empty
  | @insert x T hx ih =>
    rw [← singleton_union]
    have q := p.join (disjoint_singleton_left.mpr hx)
    by_cases e : x ∈ support (marks W f)
    · have he := mem_pile.mp (c e)
      rcases ih with ht|ht
      · exact .inr ((q.rotate.vacant ht).trans he)
      exact q.same he ht
    have he := p.dormant (S:={x}) (by simpa using e)
    rw [← q.vacant he]
    exact ih

end FracDenom.Witness
