/-
A plane at a zero star count needs at least the shorter side in free names.
-/
import FracDenom.MajorityZero

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

omit [Fintype I] in
theorem avoid_image (f : Ω → I) (h : M.card < X.card) : ∃ x ∈ X, ∀ a ∈ M, f a ≠ x := by
  by_contra! he
  have sub : X ⊆ M.image f := by
    intro x hx
    obtain ⟨a,ha,hf⟩ := he _ hx
    exact mem_image.mpr ⟨a,ha,hf⟩
  exact (not_le.mpr h) ((card_le_card sub).trans card_image_le)

theorem Cover.thin (p : Cover 1 P Q R M F) :
    (emptyAt P).card ≤ M.card ∨ (emptyAt Q).card ≤ M.card := by
  by_contra! h
  obtain ⟨z,hz⟩ := p.zr
  have : Nonempty I := ⟨z⟩
  choose! f g k ha hk using fun a h => (p.free a h).third z
  obtain ⟨x,hx,he⟩ := avoid_image f h.1
  obtain ⟨y,hy,hg⟩ := avoid_image g h.2
  obtain ⟨a,ha'⟩ := card_pos.mp (p.need hx hy (at_zero.mpr hz))
  obtain ⟨hm,hh⟩ := hit_mem.mp ha'
  rcases (p.free a hm).meet (ha a hm) hh with e|e|e
  · exact he _ hm e
  · exact hg _ hm e
  exact hk _ hm e.symm

theorem Cover.thick (p : Cover 1 P Q R M F) : 2 ≤ (emptyAt R).card := by
  have := p.gap
  have := card_le_univ (emptyAt P)
  have := card_le_univ (emptyAt Q)
  rcases p.thin with h|h <;> omega

end FracDenom.Majority
