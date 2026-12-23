/-
Starting from a finite affine presentation, decide universality
and find all the independent folds with the same two blocks.
-/
import FracDenom.LowCriterion

open SimpleGraph Finset
namespace FracDenom.Low
open Interpolation Swing Erasure

variable {p t : ℕ} {f : ℕ → ℕ} {E : Finset ℕ}

theorem two_steps (h : Step f p) : Step f (2*p) := by
  have hp := h.pos
  refine ⟨by omega,h.zero,fun s hs => ?_⟩
  rw [two_mul,← add_assoc,h.shift (s+p) (by omega),h.shift s (by omega),h.shift p le_rfl,
    add_assoc]

theorem cutoff (h : Step f p) (he : Gap f t) : t < 2*p := by
  obtain ⟨V,i,G,hu,hg⟩ := he
  by_contra! hh
  have hp := h.pos
  have hl := ((foldPrice.series G).add (t-p) p).trans
    (Nat.add_le_add (hg _ (by omega)) (hg _ (by omega)))
  rw [← h.shift _ (by omega),Nat.sub_add_cancel (by omega : p ≤ t)] at hl
  exact hu.not_ge hl

theorem trivial_bound (f : ℕ → ℕ) (s : ℕ) : 0*s ≤ 1*f s := by simp

abbrev allLayers (h : Step f p) := layer h (Erasure.none p) (trivial_bound f)

def agrees (h : Step f p) :=
  ∀ s ≤ rangeBound p (Fintype.card (Palettes.Point (allLayers h))),
    foldPrice (Palettes.graph (allLayers h)) s = f s

theorem checked_price (h : Step f p) (hp : 3 ≤ f 1) : Price f ↔ agrees h := by
  refine ⟨fun e _ _ => (recognizes h (trivial_bound f)).mp e _,fun he => ?_⟩
  let V := Palettes.Point (allLayers h)
  let G := Palettes.graph (allLayers h)
  have hu : f 1 ≤ Fintype.card V := by
    have := h.pos
    have hh : foldPrice G 1 ≤ 1*Fintype.card V := (HasFold.each G 1).bound
    rw [he 1 (le_max_of_le_left (by omega)),one_mul] at hh
    exact hh
  obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
  apply (recognizes h (trivial_bound f)).mpr
  exact fun s => le_antisymm (fits h _ _ _ (notMem_empty _))
    (from_pieces v (series h (G := G) (fun _ hs => he _ (le_max_of_le_left hs)))
      (fun _ hs => (he _ (le_max_of_le_right hs)).ge) s)

def exposed (h : Step f p) (t : ℕ) :=
  ∃ ht : t < 2*p, ¬HasFold (Erasure.product (two_steps h)
    (Erasure.singleton ht) (trivial_bound f)) t (f t)

theorem exact_test (h : Step f p) (t : ℕ) : Gap f t ↔ exposed h t := by
  refine ⟨fun e => ⟨cutoff h e,(detect (two_steps h) (trivial_bound f) (cutoff h e)).mp e⟩,?_⟩
  exact fun ⟨ht,he⟩ => (detect (two_steps h) (trivial_bound f) ht).mpr he

theorem recognize (h : Step f p) (E : Finset ℕ) : Universal f E ↔
    3 ≤ f 1 ∧ agrees h ∧ ∀ t ∈ E, exposed h t := by
  simp only [unrestricted,← exact_test]
  exact and_congr_right fun hp => and_congr_left fun _ => checked_price h hp

end FracDenom.Low
