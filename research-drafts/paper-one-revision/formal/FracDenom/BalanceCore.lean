/-
One addition and one optional change of anchor. The first two
arguments always give the carried count. The first and third
arguments give the signal.
-/
import FracDenom.BalanceLink

namespace FracDenom.Balance
open Excess Halves

variable {Ω : Type} [DecidableEq Ω] {k m x y z n : ℕ} {D A U W : State Ω k} {P : Rule}

def bounds := require (.low 64) (side₁₃ (.low 80) (side₂₃ (.high 64) idle))

theorem bounds_draw : Draw bounds 3 :=
  (((Draw.nil.second (by decide)).first (by decide)).side (by decide))

def core (P : Rule) := node
  (node P.swap bounds (fan (.high 20) (.low 84) (.low 76)))
  idle (fan .edge .edge .edge)

theorem Draw.core (h : Draw P n) : Draw (Balance.core P) (n+13) :=
  Draw.node (Draw.node h.swap bounds_draw (fan_draw (by decide) (by decide) (by decide)))
    Draw.nil (fan_draw (by decide) (by decide) (by decide))

theorem core_le [Fintype Ω] (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (h : (core P).holds false m D A W) :
    ∃ U, P.holds false m A D U ∧ meet A D + meet A U ≤ 2*meet D W + 56*m := by
  obtain ⟨V,⟨U,p,⟨dv,du,vu,_⟩,F,fa,fv,fu⟩,_,E,ea,ew,ev⟩ := h
  have uv : meet U V ≤ 64*m := by rw [meet_comm]; exact vu
  have ha : Add m A D U V W E F :=
    ⟨du,dv,uv,fu,fv,fa,sym _ _ ea,sym _ _ ev,sym _ _ ew⟩
  exact ⟨U,p,ha.bound hk hn⟩

theorem core_fill [Fintype Ω] (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (hx : 28*m ≤ x ∧ x ≤ 36*m) (hy : 28*m ≤ y ∧ y ≤ 36*m)
    (he : x+y = 2*z+56*m) (A D : State Ω k) (had : meet A D = x)
    (fill : ∀ U, meet A U = y → P.holds true m A D U) :
    ∃ W, (core P).holds true m D A W ∧ meet D W = z := by
  obtain ⟨U,V,W,E,F,h,au,dw,du,dv,uv,fu,fv,fa⟩ := add_fill hn hk hx hy he A D had
  exact ⟨W,⟨V,⟨U,fill _ au,⟨dv.symm,du.symm,(meet_comm V U).trans uv,trivial⟩,
    F,fa,fv.symm,fu.symm⟩,trivial,E,sym _ _ h.ae,sym _ _ h.we,sym _ _ h.ve⟩,dw⟩

def flip (P : Rule) := node (lower 64 48 48) P.turn idle

theorem Draw.flip (h : Draw P n) : Draw (Balance.flip P) (n+6) := by
  rw [show n+6 = 5+n+0+1 by omega]
  exact Draw.node (lower_draw (by decide) rfl) h.turn Draw.nil

theorem flip_le (h : (flip P).holds false m A D U) :
    ∃ D', P.holds false m A D' U ∧ 64*m ≤ meet A D + meet A D' := by
  obtain ⟨D',⟨_,hh,_⟩,p,_⟩ := h
  exact ⟨D',p,hh⟩

theorem flip_fill [Fintype Ω] (hn : Fintype.card Ω = 256*m) (hk : k = 96*m)
    (A D U : State Ω k) (hx : 28*m ≤ meet A D ∧ meet A D ≤ 36*m)
    (fill : ∀ D', meet A D + meet A D' = 64*m → P.holds true m A D' U) :
    (flip P).holds true m A D U := by
  obtain ⟨D',dis,he⟩ := neighbor hn hk A D (v := 64*m-meet A D) (by omega) (by omega)
  have ht : meet A D + meet A D' = 64*m := by omega
  exact ⟨D',⟨dis,ht.symm,fun _ => by omega⟩,fill _ ht,trivial⟩

end FracDenom.Balance
