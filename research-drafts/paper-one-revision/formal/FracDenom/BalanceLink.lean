/-
A six-edge comparison preserves every integer in the central
range with arbitrary named lists at both ends. Two further edges
can shift this range to that of the addition rule.
-/
import FracDenom.BalanceSum

namespace FracDenom.Balance
open Excess Halves

variable {Ω : Type} [DecidableEq Ω] {k m a b i j : ℕ} {X U V : State Ω k} {P Q : Rule}

def via (P Q : Rule) := node P Q.turn idle

theorem Draw.via (h : Draw P i) (g : Draw Q j) : Draw (Balance.via P Q) (i+j+1) :=
  Draw.node h g.turn Draw.nil

def pair := via (upper 64 16 16) (lower 64 48 48)

theorem pair_draw : Draw pair 11 :=
  (upper_draw (by decide) (by decide)).via (lower_draw (by decide) (by decide))

theorem pair_le (h : pair.holds false m X U V) : meet X U ≤ meet X V := by
  obtain ⟨T,⟨_,hu,_⟩,⟨_,hv,_⟩,_⟩ := h
  change meet X U + meet X T ≤ 64*m at hu
  change 64*m ≤ meet X T + meet X V at hv
  omega

theorem pair_fill (h : Hop X a b U V) (ha : 28*m ≤ a ∧ a ≤ 36*m) (he : a+b = 64*m) :
    pair.holds true m X U V := by
  obtain ⟨hu,hv,T,ht,dis,dis'⟩ := h
  exact ⟨T,⟨dis,show meet X U + meet X T = 64*m by omega,fun _ => by omega⟩,
    ⟨dis',show 64*m = meet X T + meet X V by omega,fun _ => by omega⟩,trivial⟩

def line : Rule :=
  ⟨fun b m X U V => cmp b (meet X U) (meet X V) ∧
    (b = true → 28*m ≤ meet X U ∧ meet X U ≤ 36*m)⟩

theorem line_draw : Draw line 35 := by
  refine Draw.edit ?_ (pair_draw.via (pair_draw.via pair_draw))
  intro Ω _ _ k m hn hk X U V
  constructor
  · rintro ⟨L,h₁,⟨R,h₂,h₃,_⟩,_⟩
    exact ⟨(pair_le h₁).trans ((pair_le h₂).trans (pair_le h₃)),by simp⟩
  rintro ⟨e,h⟩
  have he := h rfl
  have eq : meet X U + (64*m-meet X U) = 64*m := by omega
  change meet X U = meet X V at e
  obtain ⟨L,R,h₁,h₂,h₃⟩ := six hn hk X U V rfl e.symm he eq
  exact ⟨L,pair_fill h₁ he eq,⟨R,pair_fill h₂ he eq,pair_fill h₃ he eq,trivial⟩,trivial⟩

def shift (i : ℕ) : Rule :=
  ⟨fun b m X U V => cmp b (meet X U + (28+i)*m) (meet X V) ∧
    (b = true → 2*m ≤ meet X U ∧ meet X U ≤ 6*m)⟩

theorem shift_draw (hi : i ≤ 1) : Draw (shift i) 47 := by
  have g := (upper_draw (s := 36) (c := 2) (d := 30) (by decide) rfl).via
    (lower_draw (s := 64+i) (c := 48) (d := 48) (by omega) rfl)
  refine Draw.edit ?_ (g.via line_draw)
  intro Ω _ _ k m hn hk X U V
  have im : i*m ≤ m := (Nat.mul_le_mul_right m hi).trans (by simp)
  constructor
  · rintro ⟨R,⟨T,⟨_,h₁,_⟩,⟨_,h₂,_⟩,_⟩,⟨h₃,_⟩,_⟩
    change meet X U + meet X T ≤ 36*m at h₁
    change (64+i)*m ≤ meet X T + meet X R at h₂
    change meet X R ≤ meet X V at h₃
    rw [add_mul] at h₂
    refine ⟨?_,by simp⟩
    change meet X U + (28+i)*m ≤ meet X V
    rw [add_mul]
    omega
  rintro ⟨e,h⟩
  have hu := h rfl
  change meet X U + (28+i)*m = meet X V at e
  rw [add_mul] at e
  obtain ⟨T,ht,et⟩ := neighbor hn hk X U (v := 36*m-meet X U) (by omega) (by omega)
  obtain ⟨R,hr,er⟩ := neighbor hn hk X T (v := meet X V) (by omega) (by omega)
  exact ⟨R,⟨T,⟨ht,show meet X U + meet X T = 36*m by omega,fun _ => by omega⟩,
    ⟨hr,show (64+i)*m = meet X T + meet X R by rw [add_mul]; omega,fun _ => by omega⟩,
    trivial⟩,⟨er,fun _ => by omega⟩,trivial⟩

end FracDenom.Balance
