/-
At every time, split the names into active letters and a copies of each full interval.
-/
import FracDenom.OrbitWindows
import FracDenom.OrbitMotion

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}

def binOffset (z : ℕ) (i : Site p) := -(p.n:Site p)*i-(p.n:Site p)-z

def index (p : Band) (a z : ℕ) : Slot p a → ℕ
  | .inl c => (label z c).val
  | .inr (i,j) => p.n+p.q*j.val+(binOffset z i).val

theorem bound (p : Band) (a z : ℕ) (v : Slot p a) : index p a z v < size p a := by
  rcases v with c|⟨i,j⟩
  · exact lt_of_lt_of_le (ZMod.val_lt (label z c)) (Nat.le_add_right _ _)
  have hh := ZMod.val_lt (binOffset z i)
  have hs := Nat.mul_le_mul_left (p.q) j.isLt
  rw [Nat.mul_succ] at hs
  rw [index,size]; omega

theorem distinguish (z : ℕ) {i j : Site p} (he : (binOffset z i).val = (binOffset z j).val) :
    i = j := by
  have hh : binOffset z i = binOffset z j := ZMod.val_injective _ he
  apply p.cancel
  unfold binOffset at hh
  linear_combination -hh

theorem slot_inj (p : Band) (a z : ℕ) : Function.Injective (index p a z) := by
  have sm (c : Color p) : (label z c).val < p.n := ZMod.val_lt _
  rintro (c|⟨i,j⟩) (w|⟨l,k⟩) he
  · rw [index,index] at he
    exact congrArg Sum.inl (label_injective z (ZMod.val_injective _ he))
  · rw [index,index] at he; have := sm c; omega
  · rw [index,index] at he; have := sm w; omega
  rw [index,index] at he
  have h₁ := ZMod.val_lt (binOffset z i)
  have h₂ := ZMod.val_lt (binOffset z l)
  have hk : j = k := by
    apply Fin.ext
    rcases lt_trichotomy j.val k.val with hl|hl|hl
    · have := Nat.mul_le_mul_left (p.q) hl
      rw [Nat.mul_succ] at this; omega
    · exact hl
    have := Nat.mul_le_mul_left (p.q) hl
    rw [Nat.mul_succ] at this; omega
  subst k
  rw [distinguish z (show (binOffset z i).val = (binOffset z l).val by omega)]

noncomputable def place (p : Band) (a z : ℕ) : Slot p a ≃ Name p a :=
  Equiv.ofBijective (fun v : Slot p a => (z:Name p a)+index p a z v)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun v w e => slot_inj p a z (Rings.cast_eq (bound p a z v) (bound p a z w)
        (add_left_cancel e)),by simp [Slot,Color,Name,Site,ZMod.card]; rfl⟩)

theorem place_def (p : Band) (a z : ℕ) (v : Slot p a) :
    place p a z v = (z:Name p a)+index p a z v := rfl

theorem residue (p : Band) (a z : ℕ) (v : Slot p a) :
    (place p a z v-(z:Name p a)).val = index p a z v := by
  rw [place_def,add_sub_cancel_left,ZMod.val_natCast_of_lt (bound p a z v)]

end FracDenom.Orbit
