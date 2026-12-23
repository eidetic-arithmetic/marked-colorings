/-
Exchanges along the path remaining after deletion of one letter generate all permutations fixing it.
-/
import FracDenom.OrbitChoice
import FracDenom.ClockFix

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {N : ℕ} [NeZero N] {p : ZMod N} {W : Type}
open Pentagon (exchange)

theorem off_path {P : Equiv.Perm (ZMod N) → W}
    (v : ∀ x, x ≠ p → x+1 ≠ p → exchange P x (x+1)) (x y : ZMod N)
    (hx : x ≠ p) (hy : y ≠ p) : exchange P x y := by
  have ht (i : ZMod N) (hi : i ≠ p) : exchange P (p+1) i := by
    have hh (n : ℕ) (hp : n+1 < N) : exchange P (p+1) (p+↑(n+1:ℕ)) := by
      have ha (n : ℕ) (he : n+1 < N) : p+↑(n+1:ℕ) ≠ p := by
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



end FracDenom.Orbit
