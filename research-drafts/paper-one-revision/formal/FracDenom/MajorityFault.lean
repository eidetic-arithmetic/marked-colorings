/-
The exceptional cube with the two specified letters in its last two directions.
-/
import FracDenom.MajorityExact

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

structure Fault (t : ℕ) (m : Marking W) (b d e : ℕ) (y z : I) : Prop where
  cube : Cube t W
  trim : Trim t m b d e
  sum : b+d+e+2=t
  mode : Pattern (rem m.pa b) (rem m.rot.pa d) (rem m.rot.rot.pa e) m.M (trace W) y z

variable (p : Fault t m b d e y z)
include p

theorem Fault.q (i : I) : m.rot.pa i ≤ d+1 := by
  have h := p.mode.qy i
  unfold rem at h
  split at h <;> omega

theorem Fault.r (i : I) : m.rot.rot.pa i ≤ e+1 := by
  have h := p.mode.rz i
  unfold rem at h
  split at h <;> omega

theorem Fault.low : m.rot.pa y ≤ d ∧ m.rot.rot.pa z ≤ e := by
  have h₁ := p.mode.second
  have h₂ := p.mode.third
  unfold rem at h₁ h₂
  omega

theorem Fault.avoid (i : I) : ∃ u, m.pa u ≤ b ∧ u ≠ i := by
  obtain ⟨x,hx,v,hv,h⟩ := one_lt_card.mp p.mode.large
  have h₁ := at_zero.mp hx
  have h₂ := at_zero.mp hv
  unfold rem at h₁ h₂
  by_cases he : x = i
  · exact ⟨v,by omega,fun g => h (he.trans g.symm)⟩
  exact ⟨x,by omega,he⟩

theorem Fault.free (ha : a ∈ m.M) :
    ∃ v, a ∈ stock m.M (trace W) v y ∧ Around (trace W a) v y z := by
  obtain ⟨i,-,g,h⟩ := p.mode.ball (p.trim.remainder p.cube p.sum) ha
  exact ⟨i,g,h⟩

theorem Fault.other (i : I) : ∃ j, i ≠ j := by
  have hs := p.cube.size
  by_contra! he
  have hu : (univ : Finset I) ⊆ {i} := fun j _ => mem_singleton.mpr (he j).symm
  have := card_le_card hu
  rw [card_univ,card_singleton] at this
  omega

end FracDenom.Majority
