/-
Exchanges along the path remaining after deletion of one letter generate all permutations fixing it.
-/
import FracDenom.ClockChoice

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Rings (arc mem_arc arc_card self_mem)
variable {a r s : ℕ} {Ω W : Type}
variable {x y : Name h a} {e : Slot h a ≃ Name h a} {σ τ : Equiv.Perm (Name h a)}
variable {B C : Site h → ListAt h a} {X Y : Active h}
variable {V : Site h → ListAt h a → Prop}
variable {U : Site h → ListAt h a → Prop} {f : Slot h a ≃ Name h a} {q : Color h}
open Pentagon (exchange)
variable {p : Site m}

theorem fix_all [Fintype Ω] [DecidableEq Ω] {P : Equiv.Perm Ω → W} {w : Ω}
    (v : ∀ x y : Ω, x ≠ w → y ≠ w → exchange P x y)
    (σ : Equiv.Perm Ω) (he : σ w = w) : P 1 = P σ := by
  let f : Equiv.Perm {x : Ω // x ≠ w} →* Equiv.Perm Ω := Equiv.Perm.ofSubtype
  have hh : σ ∈ f.range := by
    apply Equiv.Perm.mem_range_ofSubtype_iff.mpr
    intro x hx
    change x ≠ w
    intro e
    subst x
    exact Equiv.Perm.mem_support.mp hx he
  obtain ⟨τ,rfl⟩ := hh
  have hv (x y : {x : Ω // x ≠ w}) : exchange (P ∘ f) x y := by
    intro ρ
    rw [Function.comp_apply,Function.comp_apply,map_mul]
    unfold f
    rw [Equiv.Perm.ofSubtype_swap_eq]
    exact v _ _ x.property y.property _
  simpa using Pentagon.exchange.all hv 1 τ

theorem off_path {P : Equiv.Perm (Site m) → W}
    (v : ∀ x, x ≠ p → x+1 ≠ p → exchange P x (x+1)) (x y : Site m)
    (hx : x ≠ p) (hy : y ≠ p) : exchange P x y := by
  have ht (i : Site m) (hi : i ≠ p) : exchange P (p+1) i := by
    have hh (n : ℕ) (hp : n+1 < period m) : exchange P (p+1) (p+↑(n+1:ℕ)) := by
      have ha (n : ℕ) (he : n+1 < period m) : p+↑(n+1:ℕ) ≠ p := by
        intro heq
        have hf := congrArg ZMod.val (add_eq_left.mp heq)
        rw [ZMod.val_natCast_of_lt he,ZMod.val_zero] at hf
        omega
      induction n with
      | zero => simpa using Pentagon.exchange.refl P (p+1)
      | succ n ih =>
        have hu : p+↑(n.succ+1:ℕ) = p+↑(n+1:ℕ)+1 := by simp [add_assoc,one_add_one_eq_two]
        rw [hu]
        exact (ih (by omega)).trans (v _ (ha n (by omega)) (hu ▸ ha _ hp))
    have hv := ZMod.val_lt (i-p)
    have hu : (i-p).val ≠ 0 := by
      intro e
      exact hi (sub_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (i-p),e,Nat.cast_zero]))
    simpa only [show (i-p).val-1+1 = (i-p).val by omega,ZMod.natCast_zmod_val,add_sub_cancel]
      using hh ((i-p).val-1) (by omega)
  exact (ht x hx).symm.trans (ht y hy)

theorem step_exchange [DecidableEq Ω] {P : Equiv.Perm Ω → Prop} {x y : Ω}
    (v : ∀ σ, P σ → P (σ * Equiv.swap x y)) : exchange P x y := by
  intro σ
  apply propext
  refine ⟨v _,fun e => ?_⟩
  simpa [mul_assoc] using v _ e

end FracDenom.OddPal
