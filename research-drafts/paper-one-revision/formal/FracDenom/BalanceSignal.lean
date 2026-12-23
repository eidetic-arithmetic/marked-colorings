/-
Multiplication on a boundary triangle. The coefficient may have
either sign. At every intermediate triangle only the two named
counts matter, even when the triple intersection has been prescribed.
-/
import FracDenom.BalanceDigit

namespace FracDenom.Balance
open Excess Halves

variable {B d r : ℤ} {n i : ℕ}

def signal (B d r : ℤ) : Rule :=
  ⟨fun b m X Y Z => if b then
     slack B d r m (meet X Y) (meet X Z) = 0 ∧ band m (meet X Y)
   else 0 ≤ slack B d r m (meet X Y) (meet X Z)⟩

theorem zero : Draw (signal 1 0 0) 1 := by
  refine Draw.edit ?_ (Draw.nil.first (t := .low 32) (by decide))
  intro Ω _ _ k m hn hk X Y Z
  simp only [signal,side₁₃,Rule.turn,require,idle,Test.check,cmp,Bool.false_eq_true,
    ↓reduceIte,slack]
  simp only [one_mul,zero_mul,sub_zero,mul_zero,and_true]; omega

theorem one : Draw (signal 1 1 0) 35 := by
  refine Draw.edit ?_ line_draw
  intro Ω _ _ k m hn hk X Y Z
  simp only [signal,line,cmp,Bool.false_eq_true,↓reduceIte,slack,band]
  omega

theorem reverse_sign (hd : 0 ≤ d) (h : Draw (signal B d r) n) :
    Draw (signal B (-d) r) (n+6) := by
  refine Draw.edit ?_ h.flip
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · intro g
    obtain ⟨Y',p,hx⟩ := flip_le g
    change 0 ≤ slack B d r m (meet X Y') (meet X Z) at p
    change 0 ≤ slack B (-d) r m (meet X Y) (meet X Z)
    have hx' : 64*(m:ℤ) ≤ meet X Y + (meet X Y' : ℤ) := by exact_mod_cast hx
    unfold slack at *
    linarith only [p,mul_le_mul_of_nonneg_left hx' hd]
  intro g
  change slack B (-d) r m (meet X Y) (meet X Z) = 0 ∧ band m (meet X Y) at g
  obtain ⟨e,hx⟩ := g
  unfold band at hx
  apply flip_fill hn hk X Y Z (by omega)
  intro Y' he
  change slack B d r m (meet X Y') (meet X Z) = 0 ∧ band m (meet X Y')
  refine ⟨?_,by unfold band; omega⟩
  have h' : (meet X Y : ℤ) + meet X Y' = 64*m := by exact_mod_cast he
  unfold slack at *
  linarith only [e,congrArg (fun t => d*t) h']

theorem digit (hB : 0 < B) (hd : -B ≤ d ∧ d ≤ B) (hr : 0 ≤ r ∧ r < B)
    (hi : i ≤ 1) (h : Draw (signal B d r) n) :
    Draw (signal (2*B) (B+d) (r+B*i)) (n+61) := by
  refine Draw.edit ?_ (h.core.via (shift_draw hi))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨W,g,⟨hs,_⟩,_⟩
    obtain ⟨U,p,he⟩ := core_le hn hk g
    rw [meet_comm Y X] at he
    change 0 ≤ slack B d r m (meet Y X) (meet Y U) at p
    rw [meet_comm Y X] at p
    exact digit_le hB p he hs
  intro g
  change slack (2*B) (B+d) (r+B*i) m (meet X Y) (meet X Z) = 0 ∧ band m (meet X Y) at g
  obtain ⟨y,z,hy,hl,hh,he,h₁,h₂,eq⟩ := digit_eq hB hd hr g.2 g.1
  have hx := g.2
  have fill (U) (e : meet Y U = y) : (signal B d r).holds true m Y X U := by
    change slack B d r m (meet Y X) (meet Y U) = 0 ∧ band m (meet Y X)
    rw [meet_comm Y X,e]
    exact ⟨hy,hx⟩
  obtain ⟨W,hW,ew⟩ := core_fill hn hk (by unfold band at hx; omega)
    ⟨hl,hh⟩ he Y X (meet_comm Y X) fill
  exact ⟨W,hW,⟨show meet X W + (28+i)*m = meet X Z by omega,fun _ => by omega⟩,trivial⟩

end FracDenom.Balance
