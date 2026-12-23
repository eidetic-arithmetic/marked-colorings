/-
The other two weights are constant on every matching.
-/
import FracDenom.MajoritySwitch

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

theorem Fault.y_axis (σ : Equiv.Perm I) : weight (cycle W) σ = d+1 := by
  obtain ⟨i,hi,he⟩ := p.avoid (σ z)
  obtain ⟨v,hv⟩ := p.other y
  have h₀ := p.sum
  apply p.cube.rot.read (x := v) (y := σ.symm i) (d := e+b+1) (by omega)
  · refine (row_bound (D := ∅) (y := σ.symm i) (z := σ (σ.symm i)) m.rot ?_).trans ?_
    · intro a ha j k hn hj hk
      obtain ⟨u,_,g⟩ := p.free ha
      have h₁ := @g (σ (σ.symm i)) j (σ.symm i) hj
      have h₂ := @g (σ (σ.symm i)) k (σ.symm i) hk
      have ht : z ≠ σ.symm i := fun h => he (σ.eq_symm_apply.mp h).symm
      unfold Near at h₁ h₂
      grind
    rw [card_empty,add_zero,Equiv.apply_symm_apply]
    have : m.rot.rot.rot.pa i ≤ b := hi
    have := p.r (σ.symm i)
    omega
  refine (column_bound (x := v) (D := ∅) m.rot σ ?_).trans ?_
  · intro a ha j k hn hj hk
    obtain ⟨u,_,g⟩ := p.free ha
    have h₁ := @g (σ j) v j hj
    have h₂ := @g (σ k) v k hk
    unfold Near at h₁ h₂
    grind
  simpa using p.q v

theorem Fault.z_axis (σ : Equiv.Perm I) : weight (cycle (cycle W)) σ = e+1 := by
  obtain ⟨i,hi,he⟩ := p.avoid (σ.symm y)
  obtain ⟨v,hv⟩ := p.other z
  have h₀ := p.sum
  apply p.cube.rot.rot.read (x := v) (y := i) (d := b+d+1) (by omega)
  · refine (row_bound (D := ∅) (y := i) (z := σ i) m.rot.rot ?_).trans ?_
    · intro a ha j k hn hj hk
      obtain ⟨u,_,g⟩ := p.free ha
      have h₁ := @g i (σ i) j hj
      have h₂ := @g i (σ i) k hk
      have ht : y ≠ σ i := fun h => he (σ.eq_symm_apply.mpr h.symm)
      unfold Near at h₁ h₂
      grind
    rw [card_empty,add_zero]
    change m.pa i + m.rot.pa (σ i) ≤ _
    have := p.q (σ i)
    omega
  refine (column_bound (x := v) (D := ∅) m.rot.rot σ ?_).trans ?_
  · intro a ha j k hn hj hk
    obtain ⟨u,_,g⟩ := p.free ha
    have h₁ := @g j (σ j) v hj
    have h₂ := @g k (σ k) v hk
    unfold Near at h₁ h₂
    grind
  simpa using p.r v

end FracDenom.Majority
