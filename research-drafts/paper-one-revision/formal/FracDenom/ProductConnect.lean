/-
All the products used here are connected, even when none of the
factors is tight at the chosen base.
-/
import FracDenom.ProductPath

open Finset SimpleGraph
namespace FracDenom.Palettes
open Rings

variable {I : Type} [Fintype I] [Nonempty I] {p k : ℕ}

theorem connected (h : Ratio p k) (P : I → Layer p k) : (graph P).Connected := by
  have hi (j) : (P j).s ≤ (univ : Finset (Letter (P j))).card := by
    rw [card_univ,Fintype.card_fin]
    have := (P j).room h
    omega
  choose a _ ha using fun i => exists_subset_card_eq (hi i)
  refine @Connected.mk _ _ ?_ ⟨fun i => ⟨a i,ha i⟩⟩
  intro v w
  apply path (D := fun u => (graph P).Reachable v u) (Reachable.refl _) w
  intro x y i a b _ _ m h₁
  have hh (j) : (P j).s ≤ (univ \ ((x j).val ∪ (y j).val)).card := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    have hm := m.near j
    have hr := (P j).room h
    omega
  choose r hr hs using fun j => exists_subset_card_eq (hh j)
  let t : Point P := fun j => ⟨r j,hs j⟩
  have h₂ : (graph P).Adj x t :=
    fun j => ((sdiff_disjoint.mono_left (hr j)).symm).mono_left subset_union_left
  have h₃ : (graph P).Adj t y :=
    fun j => (sdiff_disjoint.mono_left (hr j)).mono_right subset_union_right
  exact h₁.trans (h₂.reachable.trans h₃.reachable)

end FracDenom.Palettes
