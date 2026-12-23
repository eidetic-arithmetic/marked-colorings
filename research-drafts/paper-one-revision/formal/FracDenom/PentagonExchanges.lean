/-
Propagate invariance under exchanges along any connected
generating family of pairs.
-/
import FracDenom.PentagonPanel

open Finset SimpleGraph
namespace FracDenom.Pentagon

variable {a z : ℕ} {i j : Site} {Ω W : Type}

variable [DecidableEq Ω] {P : Equiv.Perm Ω → W} {x y w : Ω}

def exchange (P : Equiv.Perm Ω → W) (x y : Ω) :=
  ∀ σ, P σ = P (σ * Equiv.swap x y)

theorem exchange.refl (P : Equiv.Perm Ω → W) (x : Ω) : exchange P x x :=
  fun σ => by rw [Equiv.swap_self]; rfl

theorem exchange.symm (h : exchange P x y) : exchange P y x := by
  intro σ
  rw [Equiv.swap_comm]; exact h σ

theorem exchange.trans (h : exchange P x y) (k : exchange P y w) :
    exchange P x w := by
  by_cases he : x = y
  · exact he.symm ▸ k
  by_cases hf : x = w
  · rw [hf]; exact exchange.refl _ _
  intro σ
  rw [Equiv.swap_comm,← Equiv.swap_mul_swap_mul_swap he hf,← mul_assoc,← mul_assoc,
    ← k,← h,← k]

theorem exchange.all [Finite Ω] (h : ∀ x y, exchange P x y) (σ τ : Equiv.Perm Ω) :
    P σ = P τ := by
  suffices ∀ ρ : Equiv.Perm Ω, ∀ σ, P σ = P (σ * ρ) by
    simpa only [← mul_assoc,mul_inv_cancel,one_mul] using this (σ⁻¹ * τ) σ
  intro ρ
  induction ρ using Equiv.Perm.swap_induction_on with
  | one => simp
  | swap_mul ρ x y _ ih =>
    intro σ
    rw [← mul_assoc,← ih,← h x y]

theorem exchange.five {P : Equiv.Perm (Name a) → W}
    (h : ∀ x, exchange P x (x+5)) (x y : Name a) : exchange P x y := by
  have reach (k : ℕ) : exchange P x (x+k*5) := by
    induction k with
    | zero => simp [exchange.refl]
    | succ k ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact ih.trans (h _)
  have hu : (↑(size a) : Name a) = 0 := ZMod.natCast_self _
  change (((5*a+3 : ℕ):Name a)) = 0 at hu
  rw [Nat.cast_add,Nat.cast_mul] at hu
  norm_num at hu
  have hv : (-(2*(a:Name a)+1))*5 = 1 := by linear_combination -2*hu
  have eq := reach ((y-x)*(-(2*(a:Name a)+1))).val
  rwa [ZMod.natCast_zmod_val,mul_assoc,hv,mul_one,add_sub_cancel] at eq

end FracDenom.Pentagon
