/-
The first n letters in temporal order read a window. The unit offset fixes the origin.
-/
import FracDenom.OrbitDigits

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}


def windowAt (x : Color p) : Active p :=
  ⟨arc p.m x,arc_card p.right.lt.le _⟩

def label (z : ℕ) (x : Color p) := (p.q:Color p)*x+1-z

theorem label_injective (z : ℕ) : Function.Injective (label (p := p) z) :=
  fun _ _ e => p.sec (add_right_cancel (sub_left_inj.mp e))

theorem active_letter (z : ℕ) (i : Site p) (x : Color p) :
    i ∈ tile (z:Site p) (label z x).val ↔ x ∈ arc p.m (pivot p z i) := by
  have ht := tile_at z i (label z x).val
  have hv := digit (p := p) (ZMod.val_lt (label z x)) (ZMod.val_lt (timing z i))
  rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at hv
  rw [ht,hv,mem_arc]
  have hp := pivot_eq z i
  unfold label
  constructor
  · rintro ⟨j,hj,hl,e⟩
    refine ⟨p.m-j,by omega,?_⟩
    apply p.sec
    dsimp only
    rw [Nat.cast_sub hl]
    linear_combination hp + p.mod_n - e
  rintro ⟨j,hj,rfl⟩
  refine ⟨p.m-j,by omega,by omega,?_⟩
  rw [Nat.cast_sub hj.le]
  linear_combination hp + p.mod_n

end FracDenom.Orbit
