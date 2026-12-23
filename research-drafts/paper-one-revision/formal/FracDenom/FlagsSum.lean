/-
The sum over chains of nested faces commutes with the deletion operator.
-/
import FracDenom.FlagsCone

open Finset SimpleGraph
namespace FracDenom.Flags

variable {α : Type} [DecidableEq α] {X Y : Finset α} {x y : α}
    {f g : Finset α → ZMod 2} {n : ℕ}
variable {β : Type} [DecidableEq β] {L : Finset α → β} {h k : Finset β → ZMod 2}

def sub (L : Finset α → β) : ℕ → (Finset β → ZMod 2) → Finset α → ZMod 2
  | 0, f, _ => f ∅
  | n+1, f, X => ∑ x ∈ X, sub L n (cone (L X) f) (X.erase x)

theorem sub_zero (L : Finset α → β) (n : ℕ) : sub L n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    ext X
    have he : cone (L X) 0 = 0 := by ext; simp [cone]
    simp [sub,he,ih]

theorem sub_add (L : Finset α → β) (n : ℕ) (h k : Finset β → ZMod 2) :
    sub L n (h+k) = sub L n h+sub L n k := by
  induction n generalizing h k with
  | zero => rfl
  | succ n ih =>
    ext X
    rw [sub,Pi.add_apply,sub,sub,cone_add,ih]
    simp only [Pi.add_apply,sum_add_distrib]

theorem sub_next (L : Finset α → β) (n : ℕ) (h : Finset β → ZMod 2) (X : Finset α) :
    sub L (n+1) h X = d (sub L n (cone (L X) h)) X := by rw [sub,d]

theorem commute (L : Finset α → β) (n : ℕ) (h : Finset β → ZMod 2) :
    sub L (n+1) (d h) = d (sub L n h) := by
  induction n generalizing h with
  | zero =>
    ext X
    rw [sub_next,d_cone,sub_add]
    have ht : sub L 0 (d (cone (L X) h)) = 0 := by ext; simp [sub,d]
    rw [ht,add_zero]
  | succ n ih =>
    ext X
    rw [sub_next,d_cone,sub_add,ih,d_add,Pi.add_apply,twice,add_zero]

end FracDenom.Flags
