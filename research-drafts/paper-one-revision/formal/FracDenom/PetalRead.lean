/-
Impose the high input once, on a private pair. Its count may be
larger in a coloring, but equality suffices to fill all lists.
-/
import FracDenom.PetalBinary

namespace FracDenom.Petal
open Excess Halves Balance

variable {a b d x t : ℕ}

theorem read (hb : b ≤ a) (ht : a+1 ≤ 2^t) :
    Lower (a+1) (a+1+b) true (59+160*t) := by
  obtain ⟨P,p,h⟩ := top (show 0 < a+1 by omega) ht
  have c := carry_any hb (show a < 2^t by omega)
  refine ⟨_,(c.turn.node p.turn blank).grow (by omega),?_⟩
  intro Ω _ _ k j hn hk X Y Z
  have e : (2*(a+1)-1)*j = (a+1)*j+a*j := by
    rw [show 2*(a+1)-1 = a+1+a by omega,add_mul]
  rw [add_mul (a+1) b]
  constructor
  · rintro ⟨W,g,q,_⟩
    exact g j rfl (e ▸ (h hn hk X W Z).1 q)
  intro t
  have hm := offset a j
  obtain ⟨W,hw⟩ := choose (by omega : 2*k ≤ _) X (u := (a+1)*j+a*j) (by omega)
  exact ⟨W,⟨j,rfl,hw,Eq.symm t⟩,(h hn hk X W Z).2 (e.trans hw.symm),trivial⟩

theorem middle (hd : 0 < d) (ht : d ≤ 2^t) (hx : d ≤ x ∧ x ≤ 2*d) :
    Lower d x true (59+160*t) := by
  by_cases e : x = 2*d
  · subst x
    exact (constant (by decide : 2 ≤ 3)).grow (by omega)
  have h := read (a := d-1) (b := x-d) (t := t) (by omega) (by omega)
  rwa [Nat.sub_add_cancel hd,Nat.add_sub_of_le hx.1] at h

end FracDenom.Petal
