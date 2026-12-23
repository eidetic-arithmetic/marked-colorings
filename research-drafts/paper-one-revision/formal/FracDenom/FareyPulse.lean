/-
There cannot be changes two positions apart. Each change
must be within n backward steps of length k from the hole.
Multiplication by n makes the two candidate ranges disjoint.
-/
import FracDenom.FareyFollow

open Finset SimpleGraph
namespace FracDenom.Farey
open Rings

variable {p k t n : ℕ} [NeZero p] {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {f : Fold (circle p k) Ω t} {a j : ZMod p} {c : Ω → ZMod p}

omit [NeZero p] in
theorem inverse (hn : n*k = p*t+1) : (k:ZMod p)*n = 1 := by
  rw [mul_comm,← Nat.cast_mul,hn]
  simp

theorem pulse (h : Ratio p k) (b : Filled f c j)
    (hn : n*k = p*t+1) (hp : n < p) (hc : Fintype.card Ω = n)
    (hd : f.colors a ≠ f.colors (a+1)) :
    ∃ i : ℕ, i ≤ n ∧ j*n = a*n+i := by
  classical
  have hu := inverse hn
  by_contra! he
  have hl (i : ℕ) (hi : i ≤ n) : ∃ o, c o = a+i*k := by
    induction i with
    | zero =>
      have hx : a+1 ≠ j := fun e => he n le_rfl (by rw [← e,add_mul,one_mul])
      simpa only [Nat.cast_zero,zero_mul,add_zero] using first_end h b hx hd
    | succ i ih =>
      have hx : a+i*k ≠ j := fun e => he i (by omega) (by rw [← e,add_mul,mul_assoc,hu,mul_one])
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact follow h b hx (ih (by omega))
  choose u hv using fun i : Fin (n+1) => hl i.val (Nat.le_of_lt_succ i.isLt)
  have hi : Function.Injective u := by
    intro i l e
    have hh := congrArg (fun x : ZMod p => x*n) (add_left_cancel
      ((hv i).symm.trans ((congrArg c e).trans (hv l))))
    rw [mul_assoc,hu,mul_one,mul_assoc,hu,mul_one] at hh
    exact Fin.ext (cast_eq (by omega) (by omega) hh)
  have := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin,hc] at this
  omega

theorem sparse (h : Ratio p k) (hp : 2*k+2 ≤ p) (hn : n*k = p*t+1)
    (hl : 3*n < p) (hc : Fintype.card Ω = n) (f : Fold (circle p k) Ω t) :
    f.colors 0 = f.colors 1 ∨ f.colors 2 = f.colors 3 := by
  obtain ⟨c,j,b⟩ := fill h f (by rw [hc,hn]) hp
  by_contra! hu
  obtain ⟨i,hi,he⟩ := pulse (a := 0) h b hn (by omega) hc (by simpa using hu.1)
  obtain ⟨l,hl',he'⟩ := pulse (a := 2) h b hn (by omega) hc (by norm_num; exact hu.2)
  rw [zero_mul,zero_add] at he
  have hw : (i:ZMod p) = ↑(2*n+l : ℕ) := he.symm.trans (by rw [he']; push_cast; rfl)
  have := cast_eq (by omega) (by omega) hw
  have hn' := Nat.pos_of_mul_pos_right (show 0 < n*k by omega)
  omega

end FracDenom.Farey
