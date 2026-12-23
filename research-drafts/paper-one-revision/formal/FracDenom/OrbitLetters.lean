/-
Tiles of a larger palette. The position of a letter is determined by its time to become short.
-/
import FracDenom.OrbitForce

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}


def size (p : Band) (a : ℕ) := p.n + p.q*a
def fold (p : Band) (a : ℕ) := p.m + p.h*a
instance (p : Band) (a : ℕ) : NeZero (size p a) := ⟨by unfold size; have := p.right.three; omega⟩
abbrev Name (p : Band) (a : ℕ) := ZMod (size p a)
abbrev ListAt (p : Band) (a : ℕ) := {X : Finset (Name p a) // X.card = fold p a}
abbrev Active (p : Band) := {X : Finset (Color p) // X.card = p.m}
abbrev Slot (p : Band) (a : ℕ) := Color p ⊕ (Site p × Fin a)

theorem width (p : Band) (a : ℕ) : 2*fold p a + a + 1 ≤ size p a := by
  have he := Nat.mul_le_mul_right a p.left.room
  rw [Nat.succ_mul,mul_assoc] at he
  have := p.right.room
  rw [size,fold,mul_add]
  omega

theorem excess (p : Band) (a : ℕ) : p.h*size p a = p.q*fold p a + 1 := by
  rw [size,fold,mul_add,p.gap]
  ring

theorem mod_period (p : Band) (a : ℕ) : (p.h:Site p)*size p a = 1 := by
  rw [← Nat.cast_mul,excess,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,
    zero_add,Nat.cast_one]

theorem mod_letter (p : Band) (a : ℕ) : (p.q:Name p a)*fold p a = -1 := by
  apply eq_neg_of_add_eq_zero_left
  rw [← Nat.cast_mul,← Nat.cast_succ,Nat.succ_eq_add_one,← excess,Nat.cast_mul,
    ZMod.natCast_self,mul_zero]

def point (z : Site p) (d : ℕ) := -((p.h:Site p)*(z+d))
def span (p : Band) (d : ℕ) := if d = 0 then p.h-1 else p.h
def tile (z : Site p) (d : ℕ) : Finset (Site p) := arc (span p d) (point z d)
def stage (z : ℕ) (x : Name p a) : Finset (Site p) :=
  tile z (x-(z:Name p a)).val

theorem tile_at (z : ℕ) (i : Site p) (d : ℕ) :
    i ∈ tile (z:Site p) d ↔
      ∃ t : ℕ, t < span p d ∧ (d:Site p) = timing z i + p.n*(t+1) := by
  rw [tile,mem_arc]
  refine exists_congr fun t => and_congr_right fun _ => ?_
  unfold timing phase point
  push_cast
  constructor
  · intro e
    rw [← e]
    linear_combination -(z+d:Site p)*p.mod_q
  intro e
  apply p.cancel
  dsimp only
  linear_combination -(z+d:Site p)*p.mod_q - e

end FracDenom.Orbit
