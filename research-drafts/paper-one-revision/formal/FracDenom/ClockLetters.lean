/-
The palettes just above the odd-cycle price, with letters ordered by the time of their short occurrence.
-/
import FracDenom.ClockSmall

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}

def size (h a : ℕ) := period (h-1) + period h*a
def fold (h a : ℕ) := h-1 + h*a
instance (h a : ℕ) : NeZero (size h a) := ⟨by unfold size period; omega⟩
abbrev Name (h a : ℕ) := ZMod (size h a)
abbrev ListAt (h a : ℕ) := {X : Finset (Name h a) // X.card = fold h a}
abbrev Color (h : ℕ) := Site (h-1)
abbrev Active (h : ℕ) := {X : Finset (Color h) // X.card = h-1}
abbrev Slot (h a : ℕ) := Color h ⊕ (Site h × Fin a)

theorem width (h a : ℕ) : size h a = 2*fold h a + (a+1) := by
  unfold size fold period
  ring

theorem smaller_diff (hp : 0 < h) : period (h-1)+2 = period h := by unfold period; omega

theorem mod_period (hp : 0 < h) (a : ℕ) : (size h a : Site h) = -2 := by
  rw [size,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero]
  have hv := congrArg (Nat.cast : ℕ → Site h) (smaller_diff hp)
  rw [Nat.cast_add,Nat.cast_two,ZMod.natCast_self] at hv
  exact eq_neg_of_add_eq_zero_left hv

theorem mod_letter (hp : 0 < h) (a : ℕ) :
    (period h : Name h a)*(a+1) = 2 := by
  have hv : period h*(a+1) = size h a + 2 := by
    rw [size,Nat.mul_succ]; have := smaller_diff hp; omega
  have ht := congrArg (Nat.cast : ℕ → Name h a) hv
  rw [Nat.cast_mul,Nat.cast_succ,Nat.cast_add,Nat.cast_two,ZMod.natCast_self,zero_add] at ht
  exact ht

theorem inject_two (h : ℕ) : Function.Injective fun i : Site h => 2*i := by
  intro i j e
  change 2*i = 2*j at e
  linear_combination (i-j)*twice h - (h:Site h)*e

def point (z : Site h) (d : ℕ) := -((h:Site h)*(z+d))

def span (h d : ℕ) := if d = 0 then h-1 else h

def tile (z : Site h) (d : ℕ) : Finset (Site h) := arc (span h d) (point z d)

def stage (z : ℕ) (x : Name h a) : Finset (Site h) :=
  tile z (x-(z:Name h a)).val

theorem tile_at (z : ℕ) (i : Site h) (d : ℕ) :
    i ∈ tile (z:Site h) d ↔ ∃ t : ℕ, t < span h d ∧
      phase 1 2 z i = ↑(d+2*t+2) := by
  rw [tile,mem_arc]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  unfold phase point
  push_cast
  constructor
  · intro e
    rw [← e]
    linear_combination -(z+d:Site h)*twice h
  intro e
  apply inject_two h
  linear_combination -(z+d:Site h)*twice h - e

end FracDenom.OddPal
