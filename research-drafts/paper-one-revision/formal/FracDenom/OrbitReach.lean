/-
An adjacent transposition of the active alphabet has a phase with a fixed site at or next to every site.
-/
import FracDenom.OrbitTurning

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Rings (arc mem_arc mem_val arc_card self_mem)
variable {x y : Color p}


def Local (i j : Site p) := j = i ∨ j = i+p.h ∨ i = j+p.h

theorem outside (hx : x ≠ y) (hy : x ≠ y+(p.m:Color p)) :
    y+(p.m:Color p)-1 ∈ arc p.m x ↔ y+(p.m:Color p)-1+1 ∈ arc p.m x := by
  by_cases hu : y+(p.m:Color p)-1 ∈ arc p.m x
  · refine iff_of_true hu (by_contra fun hv => hx ?_)
    have hh := crossing hu hv
    linear_combination -hh
  refine iff_of_false hu (fun hv => hy ?_)
  have hh := entering hu hv
  linear_combination -hh

theorem different (p : Band) : (p.m:Color p) ≠ 0 ∧ (p.m:Color p)+p.m ≠ 0 := by
  have := p.right.room
  have := p.right.den
  constructor <;> intro h <;> have he := congrArg ZMod.val h
  · rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at he
    omega
  rw [← Nat.cast_add,ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at he
  omega

theorem good_time (x : Color p) : ∃ z, ∀ i : Site p, ∃ j, Local i j ∧
    (x ∈ arc p.m (pivot p z j) ↔ x+1 ∈ arc p.m (pivot p z j)) := by
  let y := x+1-(p.m:Color p)
  obtain ⟨z,hz,hv⟩ := away (p := p) ((p.q:Color p)*y-((p.q-1:ℕ):Color p))
    ((p.q:Color p)*(y+(p.m:Color p)))
  refine ⟨z,fun i => ?_⟩
  have use (j : Site p) (ha : pivot p z j ≠ y) (hb : pivot p z j ≠ y+p.m) :
      x ∈ arc p.m (pivot p z j) ↔ x+1 ∈ arc p.m (pivot p z j) := by
    simpa [y] using outside ha hb
  obtain ⟨h₁,h₂⟩ := different p
  by_cases h : pivot p z i = y
  · refine ⟨i-p.h,Or.inr (Or.inr (sub_add_cancel ..).symm),use _ ?_ ?_⟩
    · rw [prior_value hz h]; exact fun e => h₁ (by linear_combination -e)
    rw [prior_value hz h]; exact fun e => h₂ (by linear_combination -e)
  by_cases he : pivot p z i = y+p.m
  · refine ⟨i+p.h,Or.inr (Or.inl rfl),use _ ?_ ?_⟩
    · rw [next_value hv he]; exact fun e => h₂ (by linear_combination e)
    rw [next_value hv he]; exact fun e => h₁ (by linear_combination e)
  exact ⟨i,Or.inl rfl,use _ h he⟩

end FracDenom.Orbit
