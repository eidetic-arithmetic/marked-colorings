/-
Lower bounds on one pair. In the exact version the construction
extends at equality. The stronger version extends at every higher
count as well. The third list is free in both cases.
-/
import FracDenom.BalanceClose
import FracDenom.DyadLists

namespace FracDenom.Balance
open Excess Halves

def Gives (d x : ℕ) (eqOnly : Bool) (n : ℕ) :=
  ∃ P, Draw P n ∧ ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k j},
    Fintype.card Ω = 256*(d*j) → k = 96*(d*j) → ∀ A B C : State Ω k,
    (P.holds false (d*j) A B C → x*j ≤ meet A B) ∧
    (cmp eqOnly (x*j) (meet A B) → P.holds true (d*j) A B C)

variable {d r x y z n l t k : ℕ} {q : Bool}

theorem Gives.grow (h : Gives d x q n) (e : n ≤ l) : Gives d x q l := by
  obtain ⟨P,g,h⟩ := h
  exact ⟨P,g.grow e,h⟩

theorem Gives.exact (h : Gives d x false n) : Gives d x true n := by
  obtain ⟨P,g,h⟩ := h
  refine ⟨P,g,?_⟩
  intro Ω _ _ k j hn hk A B C
  obtain ⟨a,b⟩ := h hn hk A B C
  exact ⟨a,fun u => b (Eq.le u)⟩

theorem gives_constant (hc : x ≤ 96) : Gives d (x*d) true 1 := by
  refine ⟨_,Draw.nil.side (t := .low x) hc,?_⟩
  intro Ω _ _ k j hn hk A B C
  rw [mul_assoc]
  exact ⟨fun t => t.1,fun t => ⟨t,trivial⟩⟩

theorem gives_fraction (hd : 0 < d) (hr : r < d) (ht : d ≤ 2^t) :
    Gives d (32*d+r) true (116+67*t) := by
  rw [show 116+67*t = 115+67*t+0+0+1 by omega]
  refine ⟨_,(part_draw hd hr ht).node Draw.nil Draw.nil,?_⟩
  intro Ω _ _ k j hn hk A B C
  constructor
  · rintro ⟨W,hW,_⟩
    exact part_le hd hW
  intro h
  obtain ⟨W,hW⟩ := part_fill (t := t) hn hk hr A B (Eq.symm h)
  exact ⟨W,hW,trivial,trivial⟩

theorem middle {Ω : Type} [DecidableEq Ω] (hx : x ≤ k) (hy : y ≤ k)
    (he : x+y = z+k) (A B : State Ω k) (h : cmp q z (meet A B)) :
    ∃ W : State Ω k, cmp q x (meet A W) ∧ cmp q y (meet B W) := by
  cases q
  · change z ≤ meet A B at h
    have h₀ := meet_le A B
    let s := max x (meet A B)
    let r := meet A B + k - s
    have hs : s ≤ k := max_le hx h₀
    have hr : r ≤ k := by unfold r s; omega
    obtain ⟨W,a,b⟩ := Dyad.middle hs hr
      (show s+r = meet A B+k by unfold r; omega) A B rfl
    rw [meet_comm] at b
    exact ⟨W,show x ≤ meet A W by unfold s at a; omega,
      show y ≤ meet B W by unfold r s at b; omega⟩
  obtain ⟨W,a,b⟩ := Dyad.middle hx hy he A B (Eq.symm h)
  exact ⟨W,a.symm,b.symm.trans (meet_comm _ _)⟩

theorem Gives.series (h : Gives d x q n) (g : Gives d y q l)
    (hx : x ≤ 96*d) (hy : y ≤ 96*d) (e : x+y = z+96*d) : Gives d z q (n+0+l+1) := by
  obtain ⟨P,p,h⟩ := h
  obtain ⟨Q,s,g⟩ := g
  refine ⟨_,p.turn.node Draw.nil s.turn,?_⟩
  intro Ω _ _ k j hn hk A B C
  have he : x*j+y*j = z*j+k := by rw [← add_mul,e,add_mul,mul_assoc 96,hk]
  constructor
  · rintro ⟨W,hW,_,gW⟩
    have a := (h hn hk A W B).1 hW
    have b := (g hn hk B W C).1 gW
    have c := Dyad.triangle A W B
    rw [meet_comm B W] at b
    omega
  intro t
  rw [← mul_assoc] at hk
  obtain ⟨W,a,b⟩ := middle ((Nat.mul_le_mul_right j hx).trans_eq hk.symm)
    ((Nat.mul_le_mul_right j hy).trans_eq hk.symm) he A B t
  rw [mul_assoc] at hk
  exact ⟨W,(h hn hk A W B).2 a,trivial,(g hn hk B W C).2 b⟩

end FracDenom.Balance
