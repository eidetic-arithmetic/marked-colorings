/-
Shifting by m and subtracting m by series preserve the same
ceiling at every scale. A shift extends at all larger counts.
-/
import FracDenom.CeilBound

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {q x n l t : ℕ} {s : Bool}

theorem Bound.down (h : Bound q (x+q) s n) (g : Bound q (2*q) s l)
    (hq : 0 < q) (hx : x ≤ 2*q) : Bound q x s (n+0+l+1) := by
  obtain ⟨P,p,h⟩ := h
  obtain ⟨Q,r,g⟩ := g
  refine ⟨_,p.turn.node blank r.turn,?_⟩
  intro Ω _ _ k m hn hk A B C
  have he : height q (x+q) m + height q (2*q) m = height q x m+k := by
    rw [height_const hq,height_add hq]; omega
  constructor
  · rintro ⟨W,hW,_,gW⟩
    have a := (h hn hk A W B).1 hW
    have b := (g hn hk B W C).1 gW
    have c := Dyad.triangle A W B
    rw [meet_comm B W] at b
    omega
  intro d
  obtain ⟨W,a,b⟩ := Balance.middle
    ((height_bound hq (by omega : x+q ≤ 3*q) m).trans_eq hk.symm)
    ((height_bound hq (by omega : 2*q ≤ 3*q) m).trans_eq hk.symm) he A B d
  exact ⟨W,(h hn hk A W B).2 a,trivial,(g hn hk B W C).2 b⟩

theorem Bound.up (h : Bound q x true n) (hq : 0 < q) : Bound q (x+q) false (n+8) := by
  obtain ⟨R,r,h⟩ := h
  have a := (r.turn.second (t := .edge) (by decide)).node blank blank
  have b := (blank.first (t := .edge) (by decide)).second (t := .edge) (by decide)
  have c := (b.node a.turn.swap blank).first (t := .edge) (by decide)
  have g := (c.second (t := .edge) (by decide)).node blank blank
  refine ⟨_,g.grow (by omega),?_⟩
  intro Ω _ _ k m hn hk P Q T
  rw [height_add hq]
  constructor
  · rintro ⟨A,⟨qa,pa,C,⟨qc,pc,_⟩,⟨B,⟨cb,u⟩,_,_⟩,_⟩,_,_⟩
    have j : Dyad.Shift A B C P Q := ⟨sym _ _ pa,sym _ _ qa,sym _ _ pc,sym _ _ qc,cb⟩
    have z := j.bound (a := m) (e := 0) (by omega) (by omega)
    exact (Nat.add_le_add_right ((h hn hk A B C).1 u) _).trans z
  intro v
  obtain ⟨A,B,C,e,j⟩ := Petal.raise_lists hn hk P Q v
  exact ⟨A,⟨sym _ _ j.ad,sym _ _ j.ac,C,⟨sym _ _ j.cd,sym _ _ j.cc,trivial⟩,
    ⟨B,⟨j.cb,(h hn hk A B C).2 e.symm⟩,trivial,trivial⟩,trivial⟩,trivial,trivial⟩

theorem medium (hq : 0 < q) (ht : q ≤ 2^t) (hx : x ≤ 2*q) :
    Bound q x true (11+90*t) := by
  by_cases u : q ≤ x
  · exact (Rounded.middle hq ht u hx).grow (by omega)
  exact ((Rounded.middle hq ht (x := x+q) (by omega) (by omega)).down
    (fixed hq (by decide)) hq hx).grow (by omega)

theorem threshold (hq : 0 < q) (ht : q ≤ 2^t) (hx : x ≤ 3*q) :
    Bound q x false (29+90*t) := by
  by_cases u : q ≤ x
  · have h := (Rounded.medium hq ht (x := x-q) (by omega)).up hq
    rw [Nat.sub_add_cancel u] at h
    exact h.grow (by omega)
  have h := (Rounded.medium hq ht (x := x) (by omega)).up hq
  have g := (fixed hq (by decide : 1 ≤ 3)).up hq
  rw [show 1*q+q = 2*q by omega] at g
  exact (h.down g hq (by omega)).grow (by omega)

end FracDenom.Rounded
