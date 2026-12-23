/-
Only zero and two layers can remain after the complete star collections are removed.
-/
import FracDenom.MajorityOne
import FracDenom.MajorityPair

open Finset SimpleGraph
namespace FracDenom.Majority

open Blocks
open scoped Classical
variable {I Ω : Type} {M : Finset Ω} {F : Ω → I → I → I → Prop}
variable {X Y Z : Finset I} {a : Ω} {x y z : I} {P Q R : I → ℕ} {h : ℕ}
variable [Fintype I]

theorem cross_large {c : ℕ} (hc : 3 ≤ c) (hh : 3 ≤ h) :
    c*h+c ≤ c*(h-1)+(c-1)*(h-1)+2 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [show 3+j-1 = 2+j by omega,show 3+i-1 = 2+i by omega]
  ring_nf
  omega

theorem Cover.zero_mass (p : Cover h P Q R M F) (hh : 3 ≤ h) : mass R = 0 := by
  obtain ⟨i,hi⟩ := p.zp
  obtain ⟨j,hj⟩ := p.zq
  have ha := p.allow.cross i j
  rw [hi,hj,add_zero,mul_zero] at ha
  have hs := p.total
  have hb := cross_large p.size hh
  omega

theorem Cover.layers (p : Cover h P Q R M F) : h = 0 ∨ h = 2 := by
  have hn := p.not_one
  by_contra! he
  have hh : 3 ≤ h := by omega
  have hs := p.total
  rw [p.zero_mass hh,p.rot.zero_mass hh,p.rot.rot.zero_mass hh] at hs
  have := p.size
  have := p.free_bound
  have := Nat.mul_le_mul_left (Fintype.card I) hh
  omega

end FracDenom.Majority
