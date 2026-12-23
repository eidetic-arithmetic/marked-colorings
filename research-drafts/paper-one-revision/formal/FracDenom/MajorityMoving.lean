/-
For the varying weight, a repetition in a column is possible only if the matching misses the special pair.
-/
import FracDenom.MajorityFault

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]
variable [Fintype Ω] {W : I → I → I → Finset Ω} {m : Marking W}
variable {t b d e : ℕ}
variable {σ : Equiv.Perm I} {D : Finset Ω} {u v w : I}
variable (p : Fault t m b d e y z)
include p

theorem Fault.first_row (hn : y ≠ v ∨ z ≠ w) :
    (echoes fun i => W i v w).card ≤ m.rot.pa v + m.rot.rot.pa w := by
  rw [← add_zero (m.rot.pa v + _),← card_empty (α := Ω)]
  apply row_bound m
  intro a ha i j h hi hj
  obtain ⟨u,_,g⟩ := p.free ha
  have h₁ := @g i v w hi
  have h₂ := @g j v w hj
  unfold Near at h₁ h₂
  grind

theorem Fault.center_of_column (ha : a ∈ m.M) (h : v ≠ w)
    (hi : a ∈ W x v (σ v)) (hj : a ∈ W x w (σ w)) :
    a ∈ stock m.M (trace W) x y ∧ σ y ≠ z := by
  obtain ⟨u,hu,hg⟩ := p.free ha
  have h₁ := @hg x v (σ v) hi
  have h₂ := @hg x w (σ w) hj
  unfold Near at h₁ h₂
  have h₃ := σ.injective.ne h
  have he : u=x := by grind
  subst u
  refine ⟨hu,fun h' => ?_⟩
  have hv : y = v := σ.injective (by grind)
  have hw : y = w := σ.injective (by grind)
  exact h (hv.symm.trans hw)

theorem Fault.column (σ : Equiv.Perm I) (i : I) :
    (echoes fun j => W i j (σ j)).card ≤ m.pa i + 1 := by
  by_cases h : (stock m.M (trace W) i y).Nonempty
  · obtain ⟨a,ha⟩ := h
    rw [← card_singleton a]
    exact column_bound m σ fun _ hb _ _ hn h₁ h₂ =>
      mem_singleton.mpr (p.mode.left.uniq (p.center_of_column hb hn h₁ h₂).1 ha)
  refine (column_bound (x := i) (D := ∅) m σ (fun _ hb _ _ hn h₁ h₂ =>
    (h ⟨_,(p.center_of_column hb hn h₁ h₂).1⟩).elim)).trans (by simp)

end FracDenom.Majority
