/-
A graph realizing an ordinary price at or above three times
the fold supplies a connected free pair of the same cost.
The old graph may be disconnected.
-/
import FracDenom.TableProbe
import FracDenom.SeriesFold

open SimpleGraph Finset
namespace FracDenom.Interpolation
open Swing

variable {V : Type} {G : SimpleGraph V} {f : ℕ → ℕ} {s n : ℕ}

abbrev Hub (V : Type) := Room Unit (V ⊕ Bool)

def tip (V : Type) (i : Bool) : Hub V := outer Unit (Sum.inr i)
def past (V : Type) : V ↪ Hub V :=
  ⟨fun v => outer Unit (Sum.inl v),by intro v w; simp [outer]⟩

def linkedArms (G : SimpleGraph V) :=
  arms (V ⊕ Bool) ⊥ () ⊔ G.map (past V)

theorem linked_connected (G : SimpleGraph V) : (linkedArms G).Connected := by
  have hc : (⊥ : SimpleGraph Unit).Connected :=
    ⟨by rintro ⟨⟩ ⟨⟩; exact .rfl⟩
  exact (arm_connected hc () _).mono le_sup_left

theorem linked_pair (hn : 3*s ≤ n) (X : Bool → Palette n s) :
    Supports (linkedArms G) (tip V) X ↔ HasFold G s n := by
  constructor
  · rintro ⟨u,_⟩
    exact ⟨_,inferInstance,Fintype.card_fin n,
      ⟨u.pull (past V) (fun _ _ e => Or.inr (map_adj_apply.mpr e))⟩⟩
  rintro ⟨Ω,i,he,⟨u⟩⟩
  let w := u.relabel (Fintype.equivFinOfCardEq he)
  let Y : V ⊕ Bool → Palette n s := Sum.elim (lists id w) X
  have ha : HasFold (⊥ : SimpleGraph Unit) s n :=
    (HasFold.each _ s).pad (by simp; omega)
  obtain ⟨v,hv⟩ := arm_lists ha hn () Y
  refine ⟨⟨v.colors,v.size,?_⟩,fun j => hv (.inr j)⟩
  rintro x y (h|h)
  · exact v.separate h
  obtain ⟨x,y,h',rfl,rfl⟩ := (map_adj (past V) _ _ _).mp h
  rw [show past V x = outer Unit (Sum.inl x) from rfl,
    show past V y = outer Unit (Sum.inl y) from rfl,hv,hv]
  exact w.separate h'

theorem basis_of_price (h : Price f) (hl : ∀ s, 3*s ≤ f s) : Basis f := by
  classical
  obtain ⟨V,i,G,h⟩ := h
  refine ⟨hl,Hub V,inferInstance,linkedArms G,tip V false,tip V true,linked_connected _,
    by simp [tip,outer],fun s z n => ?_⟩
  constructor
  · rintro ⟨Ω,i,d,u,hc,hu⟩
    have he : u.joint (tip V false) (tip V true) = z := hu ()
    refine ⟨he ▸ u.joint_le _ _,(h s).ge.trans (HasFold.bound ?_)⟩
    exact ⟨Ω,i,hc,⟨u.pull (past V) (fun _ _ e => Or.inr (map_adj_apply.mpr e))⟩⟩
  rintro ⟨hz,hn⟩
  have hh := (hl s).trans hn
  obtain ⟨X⟩ := palette_nonempty (show s ≤ n by omega)
  obtain ⟨B,hB,he⟩ := target_of_size X.val X.property (by simp; omega) hz
  let Y : Palette n s := ⟨B,hB⟩
  have hu := (linked_pair hh (marks X Y)).mpr (foldPrice.le.mp ((h s).trans_le hn))
  rw [← he]
  exact (pair_orbit _ _ _ X Y).mp (support_pair.mp hu)

end FracDenom.Interpolation
