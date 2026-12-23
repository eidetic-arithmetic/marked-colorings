/-
Any cofinite collection of price upper bounds, with a specified
affine tail, has a largest graph price. A finite block suffices.
-/
import FracDenom.AtomCommon
import FracDenom.ProductConnect

open SimpleGraph Finset
namespace FracDenom.Erasure
open Swing Palettes

variable {V : Type} {p a b s t : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

structure Step (f : ℕ → ℕ) (p : ℕ) : Prop where
  pos : 0 < p
  zero : f 0 = 0
  shift : Shifts f p p (f p)

def Before (p : ℕ) (E : Finset ℕ) := ∀ t ∈ E, t < p

theorem choose_step (h : Price f) (r : ℕ) : ∃ p, r < p ∧ Step f p := by
  classical
  obtain ⟨V,i,G,hf⟩ := h
  have he : f = foldPrice G := (funext hf).symm
  subst f
  obtain ⟨q,hq,hu⟩ := simultaneous (V := fun _ : Unit => V) (fun _ => G)
  have hq' : r+1 ≤ (r+1)*q := Nat.le_mul_of_pos_right _ hq
  exact ⟨_,hq',by
    refine ⟨by omega,(foldPrice.series G).zero,Changes.at_multiple (hu ()).1 (hu ()).2 ?_⟩
    exact Nat.le_mul_of_pos_left _ (by omega)⟩

theorem Step.extend [Fintype V] (h : Step f p) (e : Before p E) (G : SimpleGraph V)
    (hg : ∀ t, 0 < t → t < 2*p → t ∉ E → foldPrice G t ≤ f t)
    (s : ℕ) (hs : s ∉ E) : foldPrice G s ≤ f s := by
  have hp := h.pos
  have hk (i : ℕ) (hi : p ≤ i) : i ∉ E := fun he => (e i he).not_ge hi
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    rcases eq_zero_or_pos s with rfl|hl
    · rw [(foldPrice.series G).zero,h.zero]
    by_cases he : s < 2*p
    · exact hg s hl he hs
    have hr : p ≤ s-p := by omega
    have hx := (foldPrice.series G).add (s-p) p
    have hu := hx.trans (Nat.add_le_add (ih _ (by omega) (hk _ hr))
      (hg p hp (by omega) (hk _ le_rfl)))
    rwa [← h.shift _ hr,Nat.sub_add_cancel (by omega : p ≤ s)] at hu

def block (p : ℕ) (E : Finset ℕ) := insert p (Ico 1 (2*p) \ E)

abbrev Slot (p : ℕ) (E : Finset ℕ) := ↥(block p E)

instance (p : ℕ) (E : Finset ℕ) : Nonempty (Slot p E) := ⟨⟨p,mem_insert_self ..⟩⟩

theorem entry (h : Step f p) (e : Before p E) (i : Slot p E) :
    0 < i.val ∧ i.val < 2*p ∧ i.val ∉ E := by
  have := h.pos
  rcases mem_insert.mp i.property with hi|hi
  · rw [hi]
    exact ⟨by omega,by omega,fun h => (e p h).false⟩
  obtain ⟨hc,hd⟩ := mem_sdiff.mp hi
  exact ⟨(mem_Ico.mp hc).1,(mem_Ico.mp hc).2,hd⟩

def layer (h : Step f p) (e : Before p E) (hl : ∀ s, a*s ≤ b*f s) (i : Slot p E) :
    Layer a b := ⟨f i.val,i.val,(entry h e i).1,hl i.val⟩

abbrev product (h : Step f p) (e : Before p E) (hl : ∀ s, a*s ≤ b*f s) :=
  Palettes.graph (layer h e hl)

end FracDenom.Erasure
