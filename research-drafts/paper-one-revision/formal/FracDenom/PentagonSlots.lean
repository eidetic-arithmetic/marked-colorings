/-
At every time, identify the names with three active letters
and a copies of each of the five pairs.
-/
import FracDenom.PentagonLetters

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}

abbrev Color := Name 0
abbrev Slot (a : ℕ) := Color ⊕ (Site × Fin a)

def offset (z : ℕ) (i : Site) := 2*i-3-z

def index (a z : ℕ) : Slot a → ℕ
  | .inl c => (c-(z:Color)).val
  | .inr (i,j) => 3+5*j.val+(offset z i).val

theorem bound (a z : ℕ) (u : Slot a) : index a z u < size a := by
  rcases u with c|⟨i,j⟩
  · have hh := ZMod.val_lt (c-(z:Color))
    change (c-(z:Color)).val < 3 at hh
    rw [index]
    exact lt_of_lt_of_le hh (by unfold size; omega)
  have hh := ZMod.val_lt (offset z i)
  rw [index,size]; omega

theorem distinguish (z : ℕ) {i j : Site} (he : (offset z i).val = (offset z j).val) :
    i = j := by
  have hh : offset z i = offset z j := ZMod.val_injective _ he
  rw [offset,offset,sub_left_inj,sub_left_inj] at hh
  exact (show Function.Injective (fun i : Site => 2*i) from by
    unfold Function.Injective; decide +kernel) hh

theorem separate (a z : ℕ) : Function.Injective (index a z) := by
  have sm (c : Color) : (c-(z:Color)).val < 3 := ZMod.val_lt _
  rintro (c|⟨i,j⟩) (d|⟨l,k⟩) h
  · rw [index,index] at h
    exact congrArg Sum.inl (sub_left_inj.mp (ZMod.val_injective _ h))
  · rw [index,index] at h; have := sm c; omega
  · rw [index,index] at h; have := sm d; omega
  rw [index,index] at h
  have h₁ := ZMod.val_lt (offset z i)
  have h₂ := ZMod.val_lt (offset z l)
  rw [distinguish z (show (offset z i).val = (offset z l).val by omega),
    show j = k from Fin.ext (by omega)]

noncomputable def place (a z : ℕ) : Slot a ≃ Name a :=
  Equiv.ofBijective (fun u : Slot a => (z:Name a)+index a z u)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun u v e => separate a z (Rings.cast_eq (bound a z u) (bound a z v)
        (add_left_cancel e)),by
        simp [Slot,Color,Name,Site,ZMod.card,size,Nat.add_comm]⟩)

theorem place_def (a z : ℕ) (u : Slot a) :
    place a z u = (z:Name a)+index a z u := rfl

end FracDenom.Pentagon
