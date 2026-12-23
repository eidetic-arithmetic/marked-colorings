/-
Free supports occupy at most the three side lengths less two inside a box.
-/
import FracDenom.MajorityBox

open Finset SimpleGraph
namespace FracDenom.Majority

variable {I : Type} {A : I → I → I → Prop} {x y z u v w : I}
variable [DecidableEq I] {X Y Z : Finset I} {a b c : I}

open scoped Classical

noncomputable def cells (X Y Z : Finset I) (A : I → I → I → Prop) :=
  (box X Y Z).filter fun p => A p.1 p.2.1 p.2.2

omit [DecidableEq I] in
theorem mem_cells :
    (x,y,z) ∈ cells X Y Z A ↔ (x ∈ X ∧ y ∈ Y ∧ z ∈ Z) ∧ A x y z := by
  simp [cells,box]

theorem small_card (h : Small A) : (cells X Y Z A).card ≤ 4 := by
  obtain ⟨i,j,k,l,g⟩ := h
  have sub : cells X Y Z A ⊆ {i,j,k,l} := by
    rintro ⟨x,y,z⟩ h
    simpa only [mem_insert,mem_singleton] using g _ _ _ (mem_cells.mp h).2
  have := card_insert_le i {j,k,l}
  have := card_insert_le j {k,l}
  have := card_insert_le k {l}
  have := card_singleton l
  have := card_le_card sub
  omega

theorem Free.box_cases (p : Free A) (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty) :
    (cells X Y Z A).card ≤ 4 ∨
      ∃ a ∈ X, ∃ b ∈ Y, ∃ c ∈ Z, cells X Y Z A ⊆ cone X Y Z a b c := by
  rcases p.shape hx.choose with ⟨u,v,w,h⟩|h
  · obtain ⟨a,ha,hu⟩ := clip hx u
    obtain ⟨b,hb,hv⟩ := clip hy v
    obtain ⟨c,hc,hw⟩ := clip hz w
    refine Or.inr ⟨a,ha,b,hb,c,hc,?_⟩
    rintro ⟨x,y,z⟩ g
    obtain ⟨⟨hi,hj,hk⟩,e⟩ := mem_cells.mp g
    apply cone_point hi hj hk
    rcases h e with ⟨f,g⟩|⟨f,g⟩|⟨f,g⟩
    · exact .inl ⟨hu _ hi f,hv _ hj g⟩
    · exact .inr (.inl ⟨hv _ hj f,hw _ hk g⟩)
    · exact .inr (.inr ⟨hw _ hk f,hu _ hi g⟩)
  exact Or.inl (small_card h)

theorem Free.box_bound (p : Free A) (hx : X.Nonempty) (hy : Y.Nonempty) (hz : Z.Nonempty)
    (hl : 6 ≤ X.card + Y.card + Z.card) :
    (cells X Y Z A).card + 2 ≤ X.card + Y.card + Z.card := by
  rcases p.box_cases hx hy hz with h|⟨a,_,b,hb,c,hc,sub⟩
  · omega
  exact (Nat.add_le_add_right (card_le_card sub) 2).trans_eq (cone_card hb hc)

end FracDenom.Majority
