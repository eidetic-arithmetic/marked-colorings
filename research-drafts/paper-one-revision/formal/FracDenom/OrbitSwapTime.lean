/-
At a suitable time, swapping a generating pair preserves at least one site in each closed neighborhood.
-/
import FracDenom.OrbitReach

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name p a} {e : Slot p a ≃ Name p a} {σ τ : Equiv.Perm (Name p a)}
variable {B C : Site p → ListAt p a} {X Y : Active p}
variable {V : Site p → ListAt p a → Prop}


theorem cast_addition {n m : ℕ} [NeZero n] [NeZero m] (h : n = m)
    (x : ZMod n) (k : ℕ) :
    (x.val:ZMod m)+k = ↑(x+(k:ZMod n)).val := by
  subst m
  simp

theorem place_next (c : Color p) :
    place p 0 0 (.inl c) + (p.q:Name p 0) = place p 0 0 (.inl (c+1)) := by
  rw [place_def,place_def,index,index,Nat.cast_zero,zero_add,zero_add,
    cast_addition (show p.n = size p 0 by simp [size])]
  have he : label 0 c + (p.q:Color p) = label 0 (c+1) := by
    unfold label; ring
  rw [he]

theorem first_stage (z : ℕ) (c : Color p) (i : Site p) :
    i ∈ stage z (place p 0 0 (.inl c)) ↔ c ∈ arc p.m (pivot p z i) := by
  rw [← base_alignment p z,align,small,active_letter]

theorem tame_time (x : Name p a) : ∃ z, ∀ i : Site p, ∃ j, Local i j ∧
    (j ∈ stage z x ↔ j ∈ stage z (x+(p.q:Name p a))) := by
  cases a with
  | zero =>
    obtain ⟨c|⟨_,u⟩,rfl⟩ := (place p 0 0).surjective x
    · obtain ⟨z,hz⟩ := good_time c
      refine ⟨z,fun i => ?_⟩
      obtain ⟨j,hj,hv⟩ := hz i
      exact ⟨j,hj,by rwa [place_next,first_stage,first_stage]⟩
    exact Fin.elim0 u
  | succ a =>
    obtain ⟨k,hk⟩ := tame p.rank (by omega) x 0
    refine ⟨0,fun i => ?_⟩
    obtain ⟨j,hj,hl,hr⟩ := stay_near p.left.den k i
    exact ⟨j,hj,hk j hl hr⟩

end FracDenom.Orbit
