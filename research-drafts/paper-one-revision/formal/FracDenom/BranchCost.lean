/-
The cost of a system of comparisons, charging the girth term only
for the variables. The bounds include all switch settings.
-/
import FracDenom.BranchHost

open Finset SimpleGraph
namespace FracDenom.Branch
open Canopy

variable {W : Type} {d g : ℕ}

def cap (d : ℕ) := degree 3 (d+6)
def price (d g b t : ℕ) :=
  b+t+72*(b*(cap d+1)^g+5*b+(d+3)*t)

def size (d g w t : ℕ) := 1500*(d+1)*((w+1)*(cap d+1)^g+t)

theorem estimate (d g w t : ℕ) : price d g (2*w+3) t ≤ size d g w t := by
  have h : 1 ≤ (cap d+1)^g := by exact Nat.one_le_pow _ _ (by omega)
  unfold price size
  generalize (cap d+1)^g = k at *
  have hl : w ≤ w*k := Nat.le_mul_of_pos_right _ h
  nlinarith only [h,hl,Nat.zero_le w,Nat.zero_le t,Nat.zero_le (d*k),Nat.zero_le (d*w*k),
    Nat.zero_le (d*t)]

theorem size_mono {w w' t t' : ℕ} (hw : w ≤ w') (ht : t ≤ t') :
    size d g w t ≤ size d g w' t' := by unfold size; gcongr

namespace Book

variable [Fintype W] [DecidableEq W] (K : Book W)

theorem charge_le (h : K.Small d) (g : ℕ) :
    charge K.full K.forest.core 3 g (cap d) ≤
      price d g (2*Fintype.card W+3) K.cost := by
  have hl := K.forest.count (frame Set.univ) (K.bounded h)
  have hc : Fintype.card K.Site = Fintype.card (Bank W)+K.cost := by
    change Fintype.card (Bank W ⊕ K.forest.X) = _
    rw [Fintype.card_sum,K.count]
  rw [charge,show Fintype.card K.forest.Site = _ from hc,Wood.card_core,price,← bank_size]
  rw [K.count] at hl
  apply Nat.add_le_add_left
  rw [show 8*3^2 = (72:ℕ) by decide]
  apply Nat.mul_le_mul_left
  rw [add_assoc (a := (Fintype.card (Bank W))*_)]
  apply Nat.add_le_add_left
  exact hl.trans (Nat.add_le_add (frame_count _) (mul_comm ..).le)

theorem realize (h : K.Small d) (g : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (P : Panel W U),
      Fintype.card U ≤ price d g (2*Fintype.card W+3) K.cost ∧
      P.Realizes (fun _ => K.Good) (cap d) g := by
  have hr : Rings.Ratio 3 1 := ⟨by decide,by decide,by decide⟩
  have hb : Base K.full K.forest.core (d+6) g :=
    K.forest.base (frame Set.univ) (K.bounded h) g
  obtain ⟨B,J,hb⟩ := build hr hb
  exact ⟨Hub B,inferInstance,inferInstance,K.panel J,hb.order.trans (K.charge_le h g),K.spec hb⟩

end Book

end FracDenom.Branch
