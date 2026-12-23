/-
Two lists outside the prescribed union can have a prescribed
difference even if the union is smaller than its largest allowed
value. This turns extension at equality into extension on a ray.
-/
import FracDenom.BalanceSeries

open Finset
namespace FracDenom.Balance
open Halves Excess

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m x d n : ℕ}

theorem raise_lists (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (P Q : State Ω k) (hp : x+32*m ≤ meet P Q) :
    ∃ A B C : State Ω k, meet A B = x ∧ Dyad.Shift A B C P Q :=
  Dyad.expand (a := 32*m) (e := 0) (by omega) (by omega) P Q hp

theorem Gives.raise (h : Gives d x true n) : Gives d (x+32*d) false (n+8) := by
  obtain ⟨R,r,h⟩ := h
  have a := (r.turn.second (t := .edge) (by decide)).node Draw.nil Draw.nil
  have b := (Draw.nil.first (t := .edge) (by decide)).second (t := .edge) (by decide)
  have c := (b.node a.turn.swap Draw.nil).first (t := .edge) (by decide)
  have g := (c.second (t := .edge) (by decide)).node Draw.nil Draw.nil
  refine ⟨_,g.grow (by omega),?_⟩
  intro Ω _ _ k j hn hk P Q T
  rw [add_mul,mul_assoc 32]
  constructor
  · rintro ⟨A,⟨qa,pa,C,⟨qc,pc,_⟩,⟨B,⟨cb,u⟩,_,_⟩,_⟩,_,_⟩
    have s : Dyad.Shift A B C P Q := ⟨sym _ _ pa,sym _ _ qa,sym _ _ pc,sym _ _ qc,cb⟩
    have z := s.bound (a := 32*(d*j)) (e := 0) (by omega) (by omega)
    exact (Nat.add_le_add_right ((h hn hk A B C).1 u) _).trans z
  intro v
  obtain ⟨A,B,C,e,s⟩ := raise_lists hn hk P Q v
  exact ⟨A,⟨sym _ _ s.ad,sym _ _ s.ac,C,⟨sym _ _ s.cd,sym _ _ s.cc,trivial⟩,
    ⟨B,⟨s.cb,(h hn hk A B C).2 e.symm⟩,trivial,trivial⟩,trivial⟩,trivial,trivial⟩

end FracDenom.Balance
