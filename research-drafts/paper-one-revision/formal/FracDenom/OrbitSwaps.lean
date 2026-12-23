/-
At positive background size each generating swap changes at most two positions.
-/
import FracDenom.OrbitExchange

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}

theorem tame (hp : 2 ≤ p.h) (ha : 0 < a) (x : Name p a) (z : ℕ) :
    Close (stage z x) (stage z (x+(p.q:Name p a))) := by
  have hn := large (p := p) ha
  have hx := ZMod.val_lt (x-(z:Name p a))
  rw [stage,stage,gap ha]
  generalize (x-(z:Name p a)).val = d at *
  by_cases hd : d+p.q < size p a
  · have ht : point (z:Site p) (d+p.q) = point (z:Site p) d := by
      rw [point,point,Nat.cast_add,ZMod.natCast_self,add_zero]
    rw [Nat.mod_eq_of_lt hd,tile,tile,ht,show span p (d+p.q) = p.h by
      rw [span,ite_eq_right (by have := p.big; omega)]]
    exact ⟨_,fun j hj _ => same_start (by omega) _ _ j hj⟩
  have ht : point (z:Site p) (d+p.q-size p a) = point (z:Site p) d+1 := by
    rw [point,point,Nat.cast_sub (by omega),Nat.cast_add,
      ZMod.natCast_self,add_zero]
    linear_combination mod_period p a
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega),tile,tile,ht,
    show span p d = p.h by rw [span,ite_eq_right (by omega)]]
  exact next_start (by omega) _ _

end FracDenom.Orbit
