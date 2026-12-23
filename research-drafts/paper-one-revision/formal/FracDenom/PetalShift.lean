/-
The ordinary series operation and the shift also apply to
a boundary pair at the smallest scale. A shift fills every
count above the resulting lower bound.
-/
import FracDenom.PetalRead
import FracDenom.BalanceSeries

open Finset
namespace FracDenom.Petal
open Halves Excess Balance

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m x y z d n l : ℕ} {q : Bool}

theorem Lower.series (h : Lower d x q n) (g : Lower d y q l)
    (hx : x ≤ 3*d) (hy : y ≤ 3*d) (e : x+y = z+3*d) : Lower d z q (n+0+l+1) := by
  obtain ⟨P,p,h⟩ := h
  obtain ⟨Q,s,g⟩ := g
  refine ⟨_,p.turn.node blank s.turn,?_⟩
  intro Ω _ _ k j hn hk A B C
  have he : x*j+y*j = z*j+k := by rw [← add_mul,e,add_mul,mul_assoc 3,hk]
  constructor
  · rintro ⟨W,hW,_,gW⟩
    have a := (h hn hk A W B).1 hW
    have b := (g hn hk B W C).1 gW
    have c := Dyad.triangle A W B
    rw [meet_comm B W] at b
    omega
  intro t
  rw [← mul_assoc] at hk
  obtain ⟨W,a,b⟩ := Balance.middle ((Nat.mul_le_mul_right j hx).trans_eq hk.symm)
    ((Nat.mul_le_mul_right j hy).trans_eq hk.symm) he A B t
  rw [mul_assoc] at hk
  exact ⟨W,(h hn hk A W B).2 a,trivial,(g hn hk B W C).2 b⟩

theorem raise_lists (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (P Q : State Ω k) (hp : x+m ≤ meet P Q) :
    ∃ A B C : State Ω k, meet A B = x ∧ Dyad.Shift A B C P Q :=
  Dyad.expand (a := m) (e := 0) (by omega) (by omega) P Q hp

theorem Lower.raise (h : Lower d x true n) : Lower d (x+d) false (n+8) := by
  obtain ⟨R,r,h⟩ := h
  have a := (r.turn.second (t := .edge) (by decide)).node blank blank
  have b := (blank.first (t := .edge) (by decide)).second (t := .edge) (by decide)
  have c := (b.node a.turn.swap blank).first (t := .edge) (by decide)
  have g := (c.second (t := .edge) (by decide)).node blank blank
  refine ⟨_,g.grow (by omega),?_⟩
  intro Ω _ _ k j hn hk P Q T
  rw [add_mul]
  constructor
  · rintro ⟨A,⟨qa,pa,C,⟨qc,pc,_⟩,⟨B,⟨cb,u⟩,_,_⟩,_⟩,_,_⟩
    have s : Dyad.Shift A B C P Q := ⟨sym _ _ pa,sym _ _ qa,sym _ _ pc,sym _ _ qc,cb⟩
    have z := s.bound (a := d*j) (e := 0) (by omega) (by omega)
    exact (Nat.add_le_add_right ((h hn hk A B C).1 u) _).trans z
  intro v
  obtain ⟨A,B,C,e,s⟩ := raise_lists hn hk P Q v
  exact ⟨A,⟨sym _ _ s.ad,sym _ _ s.ac,C,⟨sym _ _ s.cd,sym _ _ s.cc,trivial⟩,
    ⟨B,⟨s.cb,(h hn hk A B C).2 e.symm⟩,trivial,trivial⟩,trivial⟩,trivial,trivial⟩

end FracDenom.Petal
