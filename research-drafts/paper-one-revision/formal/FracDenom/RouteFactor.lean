/-
Counts are measured either upward from m or downward from 2m.
At q*a ≤ m the comparison can be filled on any prescribed
triple having the two indicated counts.
-/
import FracDenom.RouteDouble

namespace FracDenom.Exchange
open Excess Halves Balance Petal Rounded

variable {rev : Bool} {q n a m : ℕ}

def read (rev : Bool) (m a : ℕ) := if rev then 2*m-a else m+a

def factor (rev : Bool) (q : ℕ) : Rule :=
  ⟨fun b m X Y Z => if b then
    ∃ a, a ≤ m ∧ q*a ≤ m ∧ meet X Y = read rev m a ∧ meet X Z = read rev m (q*a)
  else
    ∀ a, a ≤ m → read rev m a ≤ meet X Y → read rev m (q*a) ≤ meet X Z⟩

theorem mid_read (rev : Bool) (h : a ≤ m) : m ≤ read rev m a ∧ read rev m a ≤ 2*m := by
  cases rev <;> simp [read] <;> omega

theorem factor_one (rev : Bool) : Sketch (factor rev 1) 23 := by
  refine Scheme.edit ?_ line_rule
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨e,_⟩
    change meet X Y ≤ meet X Z at e
    change ∀ a, _ → _ → _
    intro a h g
    rw [one_mul]
    exact g.trans e
  rintro ⟨a,h,_,u,v⟩
  rw [one_mul] at v
  exact ⟨u.trans v.symm,fun _ => u.symm ▸ mid_read rev h⟩

theorem factor_twice (p : Sketch (factor rev q) n) :
    Sketch (factor rev (2*q)) (n+68) := by
  refine Scheme.edit ?_ (p.via (twice_rule rev))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨U,s,t,_⟩
    change ∀ a, _ → _ → _
    intro a h g
    have u := s a h g
    have v := twice_le hn hk t
    rw [mul_assoc]
    cases rev <;> simp only [read,start,Bool.false_eq_true,↓reduceIte] at u v ⊢ <;> omega
  rintro ⟨a,h,g,u,v⟩
  rw [mul_assoc] at g v
  have b : q*a ≤ m := by omega
  have c := mid_read rev b
  have d := mid_read rev (by omega : 2*(q*a) ≤ m)
  obtain ⟨U,e⟩ := choose_third (by omega : 2*k ≤ Fintype.card Ω)
    (by omega : read rev m (q*a) ≤ k) X
  refine ⟨U,⟨a,h,b,u,e⟩,twice_fill hn hk (by omega) (by omega) ?_,trivial⟩
  rw [e,v]
  cases rev <;> simp only [read,start,Bool.false_eq_true,↓reduceIte] <;> omega

end FracDenom.Exchange
