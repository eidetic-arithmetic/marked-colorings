/-
At every time, split the names into active letters and a copies of each full interval.
-/
import FracDenom.ClockWindows
import FracDenom.ClockMotion

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}

def offset (z : ℕ) (i : Site h) := 2*i-(period (h-1):Site h)-z

def index (h a z : ℕ) : Slot h a → ℕ
  | .inl c => (2*c-(z:Color h)).val
  | .inr (i,j) => period (h-1)+period h*j.val+(offset z i).val

theorem bound (h a z : ℕ) (v : Slot h a) : index h a z v < size h a := by
  rcases v with c|⟨i,j⟩
  · exact lt_of_lt_of_le (ZMod.val_lt (2*c-(z:Color h))) (Nat.le_add_right _ _)
  have hh := ZMod.val_lt (offset z i)
  have hs := Nat.mul_le_mul_left (period h) j.isLt
  rw [Nat.mul_succ] at hs
  rw [index,size]; omega

theorem distinguish (z : ℕ) {i j : Site h} (he : (offset z i).val = (offset z j).val) :
    i = j := by
  have hh : offset z i = offset z j := ZMod.val_injective _ he
  rw [offset,offset,sub_left_inj,sub_left_inj] at hh
  exact inject_two h hh

theorem separate (h a z : ℕ) : Function.Injective (index h a z) := by
  have sm (c : Color h) : (2*c-(z:Color h)).val < period (h-1) := ZMod.val_lt _
  rintro (c|⟨i,j⟩) (w|⟨l,k⟩) he
  · rw [index,index] at he
    exact congrArg Sum.inl (inject_two _ (sub_left_inj.mp (ZMod.val_injective _ he)))
  · rw [index,index] at he; have := sm c; omega
  · rw [index,index] at he; have := sm w; omega
  rw [index,index] at he
  have h₁ := ZMod.val_lt (offset z i)
  have h₂ := ZMod.val_lt (offset z l)
  have hk : j = k := by
    apply Fin.ext
    rcases lt_trichotomy j.val k.val with hl|hl|hl
    · have := Nat.mul_le_mul_left (period h) hl
      rw [Nat.mul_succ] at this; omega
    · exact hl
    have := Nat.mul_le_mul_left (period h) hl
    rw [Nat.mul_succ] at this; omega
  subst k
  rw [distinguish z (show (offset z i).val = (offset z l).val by omega)]

noncomputable def place (h a z : ℕ) : Slot h a ≃ Name h a :=
  Equiv.ofBijective (fun v : Slot h a => (z:Name h a)+index h a z v)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun v w e => separate h a z (Rings.cast_eq (bound h a z v) (bound h a z w)
        (add_left_cancel e)),by simp [Slot,Color,Name,Site,ZMod.card]; rfl⟩)

theorem place_def (h a z : ℕ) (v : Slot h a) :
    place h a z v = (z:Name h a)+index h a z v := rfl

theorem residue (h a z : ℕ) (v : Slot h a) :
    (place h a z v-(z:Name h a)).val = index h a z v := by
  rw [place_def,add_sub_cancel_left,ZMod.val_natCast_of_lt (bound h a z v)]

end FracDenom.OddPal
