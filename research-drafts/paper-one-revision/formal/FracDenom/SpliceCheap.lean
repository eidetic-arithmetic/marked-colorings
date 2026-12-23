/-
An auxiliary graph can protect any fixed number of labels
while costing less than a prescribed price at all large folds.
-/
import FracDenom.SpliceOdd

open SimpleGraph Finset
namespace FracDenom.Splice

variable {Z : Type} [Fintype Z] {H : SimpleGraph Z}
    {a n t s : ℕ} {f : ℕ → ℕ}

theorem cheap (hf : Low.Scale f a) (ht : 0 < t)
    (hl : a*n+1 ≤ (2*a+1)*t) (h : HasFold H t n)
    (hs : (a*(t*Fintype.card Z))*t ≤ s) : HasFold H s (f s) := by
  let q := s/t
  let r := s%t
  have hq : a*(t*Fintype.card Z) ≤ q := (Nat.le_div_iff_mul_le ht).mpr hs
  have hr : r < t := Nat.mod_lt s ht
  have he : q*t+r = s := Nat.div_add_mod' s t
  have hu : a*(q*n+r*Fintype.card Z) ≤ a*f s := calc
    _ = q*(a*n)+a*(r*Fintype.card Z) := by ring
    _ ≤ q*(a*n)+q := Nat.add_le_add_left
      ((Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hr.le)).trans hq) _
    _ = q*(a*n+1) := by ring
    _ ≤ q*((2*a+1)*t) := Nat.mul_le_mul_left _ hl
    _ = (2*a+1)*(q*t) := by ring
    _ ≤ (2*a+1)*s := Nat.mul_le_mul_left _ (le_trans (Nat.le_add_right ..) he.le)
    _ ≤ _ := hf.slope _
  have hc := ((h.mul q).add (HasFold.each H r)).pad (Nat.le_of_mul_le_mul_left hu hf.pos)
  rwa [he] at hc

theorem guard (hf : Low.Scale f a) (m : ℕ) :
    ∃ (Z : Type) (_ : Fintype Z) (H : SimpleGraph Z),
      Expensive H m ∧ ∃ B, ∀ s ≥ B, HasFold H s (f s) := by
  obtain ⟨Z,i,H,hex,d,hd,h⟩ := supply m (a+1)
  refine ⟨Z,i,H,hex,_,fun _ hs => cheap hf (Nat.mul_pos (show 0 < a+1 by omega) hd) ?_ h hs⟩
  calc
    _ ≤ a*((2*(a+1)+1)*d)+d := Nat.add_le_add_left hd _
    _ = _ := by ring

end FracDenom.Splice
