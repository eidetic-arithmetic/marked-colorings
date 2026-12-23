/-
At tight products the first possible positive excess is c minus two, attained immediately before a representable fold.
-/
import FracDenom.LevelsKneser

open Finset SimpleGraph
namespace FracDenom.Levels


open Swing Interpolation
variable {f g h u : ℕ → ℕ} {c d s t p B : ℕ} {V : Type} {G : SimpleGraph V} {E : Finset ℕ}

open IntegerLine Palettes
variable {H : Finset (ℕ × ℕ)} [Nonempty H]

theorem tight_product (h : Bounds c H) (he : ∀ i ∈ H, i.2 = c*i.1) (hd : d+2 < c) :
    HasFold (graph (layer h)) t (c*t+d) ↔ t ∈ sums c H := by
  have hc := h.high
  rw [← exact_iff h]
  refine ⟨fun hy => ?_,fun hy => hy.pad (Nat.le_add_right ..)⟩
  obtain ⟨v,hv,-⟩ := (Blocks.product h hd).mp hy
  rw [← add_zero (c*t)]
  apply (Blocks.product (d := 0) h (by omega)).mpr
  exact ⟨v,hv,by simp [he _ (Subtype.property _)]⟩

theorem tight_missing (h : Bounds c H) (he : ∀ i ∈ H, i.2 = c*i.1) (ht : t ∉ sums c H) :
    c*t+(c-2) ≤ foldPrice (graph (layer h)) t := by
  have hc := h.high
  by_contra! hh
  exact ht ((tight_product h he (show c-3+2 < c by omega)).mp (foldPrice.le.mp (by omega)))

theorem tight_last (h : Bounds c H) (he : ∀ i ∈ H, i.2 = c*i.1)
    (ht : t ∉ sums c H) (hu : t+1 ∈ sums c H) :
    foldPrice (graph (layer h)) t = c*t+(c-2) :=
  le_antisymm (descent h.high ((exact_iff h).mpr hu)).bound (tight_missing h he ht)

end FracDenom.Levels
