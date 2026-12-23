/-
The canonical anchor commutes with rotation. No nearly full trace is stationary under a single rotation.
-/
import FracDenom.OrbitParallel

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
open Rings (arc mem_arc arc_card self_mem)
variable {A B : Finset (Site p)}

theorem not_zero (_hp : 0 < p.h) : (1 : Site p) ≠ 0 := by
  intro he
  have ht := congrArg ZMod.val he
  rw [ZMod.val_zero,show (1:Site p).val = 1 from by
    simpa using ZMod.val_natCast_of_lt (n := p.q) (a := 1) (by have := p.left.room; have := p.big; omega)] at ht
  omega

theorem slide (hp : 2 ≤ p.h) (u : Fits A) (v : Fits B)
    (he : ∀ i, i ∈ B ↔ i+1 ∈ A) : read B = read A-1 := by
  have ha : B ⊆ arc p.h (read A-1) := by
    intro i hi
    have := u.rep.subset ((he i).mp hi)
    rw [Rings.mem_val,sub_sub_eq_add_sub]
    exact Rings.mem_val.mp this
  have hb : A ⊆ arc p.h (read B+1) := by
    intro i hi
    have := v.rep.subset ((he (i-1)).mpr (by simpa))
    rw [Rings.mem_val,← sub_sub,sub_right_comm]
    exact Rings.mem_val.mp this
  rcases (show read A-1 = read B ∨ read A-1 = read B-1 from v.rep.host hp ha) with hs|hs
  · exact hs.symm
  have hv : read A = read B := by linear_combination hs
  rcases (show read B+1 = read A ∨ read B+1 = read A-1 from u.rep.host hp hb) with hr|hr
  · rw [hv] at hr
    exact (not_zero (by omega : 0 < p.h) (add_eq_left.mp hr)).elim
  have hu : (2:Site p) = 0 := by rw [hv] at hr; linear_combination hr
  have hh := Rings.cast_eq (p := p.q) (n := 2) (m := 0)
    (by have := p.big; omega) (by have := p.big; omega) (by simpa using hu)
  omega

theorem no_repeat (hp : 2 ≤ p.h) (u : Rich A) (he : ∀ i, i ∈ A ↔ i+1 ∈ A) : False := by
  have := u.many
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < A.card by omega)
  have hh (n : ℕ) : i+n ∈ A := by
    induction n with
    | zero => simpa
    | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact (he _).mp ih
  exact u.clear (edges _) hi (hh p.h)

theorem jump_slide (i j : Site p) : jump (i-1) (j-1) = jump i j := by
  simp [jump,sub_sub_sub_cancel_right]

end FracDenom.Orbit
