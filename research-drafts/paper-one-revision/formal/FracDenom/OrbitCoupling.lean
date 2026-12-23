/-
The same relabeling identifies two consecutive lists with one step of the active circuit.
-/
import FracDenom.OrbitSlots

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}

def small (p : Band) (a z : ℕ) : Slot p a → Finset (Site p)
  | .inl c => tile (z:Site p) (label z c).val
  | .inr (i,_) => arc p.h i

theorem background (z : ℕ) (i : Site p) (j : ℕ) :
    point (z:Site p) (p.n+p.q*j+(binOffset z i).val) = i := by
  rw [point,Nat.cast_add,ZMod.natCast_zmod_val,Nat.cast_add,Nat.cast_mul,
    ZMod.natCast_self,zero_mul,add_zero,binOffset]
  linear_combination i*p.mod_q

theorem align (p : Band) (a z : ℕ) (v : Slot p a) :
    stage z (place p a z v) = small p a z v := by
  rw [stage,residue]
  rcases v with c|⟨i,j⟩
  · rfl
  rw [index,tile,background,small,span,ite_eq_right (by have := p.right.three; omega)]

theorem cast_residue {n p : ℕ} [NeZero n] [NeZero p] (he : n = p) (x : ZMod p) (z : ℕ) :
    (z:ZMod n)+(x-(z:ZMod p)).val = ↑x.val := by
  subst p
  simp

theorem base_alignment (p : Band) (z : ℕ) : place p 0 z = place p 0 0 := by
  ext v
  rcases v with c|⟨_,j⟩
  · rw [place_def,index,place_def,index,label,label,cast_residue (show size p 0 = p.n by simp [size])]
    simp
  exact Fin.elim0 j

theorem align_next (hp : 2 ≤ p.h) (a z : ℕ) (v : Slot p a) :
    stage (z+1) (place p a z v) = small p a (z+1) v := by
  have he := residue p a z v
  rcases v with c|⟨i,j⟩
  · change _ = small p 0 (z+1) (.inl c)
    rw [← align]
    rw [base_alignment p (z+1),← base_alignment p z]
    have hf := residue p 0 z (.inl c)
    rw [index] at he hf
    cases hd : (label z c).val with
    | zero => rw [previous hp (he.trans hd),previous hp (hf.trans hd)]
    | succ d => rw [stage_succ (he.trans hd),stage_succ (hf.trans hd)]
  rw [unchanged (by rw [he,index]; have := p.right.three; omega),align]
  rfl

end FracDenom.Orbit
