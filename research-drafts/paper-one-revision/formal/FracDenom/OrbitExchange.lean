/-
Swaps at distance q generate all permutations. Adjacent starts affect two positions p.h apart.
-/
import FracDenom.OrbitPanel

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}

open Pentagon (exchange)

theorem step_unit (p : Band) (a : ℕ) :
    -(fold p a:Name p a)*p.q = (1:Name p a) := by
  linear_combination -mod_letter p a

theorem generate {P : Equiv.Perm (Name p a) → W}
    (_hp : 0 < p.h) (v : ∀ x, exchange P x (x+(p.q:Name p a)))
    (x y : Name p a) : exchange P x y := by
  have reach (k : ℕ) : exchange P x (x+(k:Name p a)*p.q) := by
    induction k with
    | zero => simp [Pentagon.exchange.refl]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ih.trans (v _)
  have eq := reach ((y-x)*(-(fold p a:Name p a))).val
  rwa [ZMod.natCast_zmod_val,mul_assoc,step_unit p,mul_one,add_sub_cancel] at eq



theorem same_start (hp : 0 < p.h) (i : Site p) (d : ℕ) :
    AtMost (last i) (arc (span p d) i) (arc p.h i) := by
  intro j hj
  unfold span
  split
  · rw [← erase_last hp,mem_erase,and_iff_right hj]
  rfl

theorem next_start (hp : 0 < p.h) (i : Site p) (d : ℕ) :
    Close (arc p.h i) (arc (span p d) (i+1)) := by
  refine ⟨i,?_⟩
  intro j hj hk
  have hv := same_start hp (i+1) d j (by rw [last,show i+1+(p.h:Site p)-1 = i+p.h by abel]; exact hk)
  have ht : j ∈ arc p.h i ↔ j ∈ arc (p.h-1) (i+1) := by
    rw [← erase_front hp,mem_erase,and_iff_right hj]
  exact ht.trans (by
    rw [hv,← erase_last hp,last,mem_erase,show i+1+(p.h:Site p)-1=i+p.h by abel,and_iff_right hk])

theorem large (ha : 0 < a) : p.q < size p a := by
  have := Nat.mul_le_mul_left (p.q) ha
  rw [Nat.mul_one] at this
  rw [size]
  have := p.right.three
  omega

theorem gap (ha : 0 < a) (x : Name p a) (z : ℕ) :
    ((x+(p.q:Name p a))-(z:Name p a)).val =
      ((x-(z:Name p a)).val+p.q)%size p a := by
  rw [add_sub_right_comm,ZMod.val_add,ZMod.val_natCast_of_lt (large ha)]

end FracDenom.Orbit
