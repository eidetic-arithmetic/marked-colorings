/-
Two overlaps represent a partial scale and count. The third
part of the moving list holds exactly the unused scale.
-/
import FracDenom.WideRegions

open Finset
namespace FracDenom.Wide
open Balance Excess Halves Petal Exchange

variable {p a m s z h k : ℕ} {Ω : Type} [DecidableEq Ω] {X Y T : State Ω k}

def step (p a : ℕ) := p+(p-a)+(a-2*p)

theorem cost (l : a ≤ 3*p) :
    p ≤ step p a ∧ step p a ≤ 2*p ∧ a ≤ p+step p a ∧ 3*p-a ≤ p+step p a := by
  unfold step; omega

theorem step_eq (p a h : ℕ) :
    step p a*h = (p*h-a*h)+(a*h-2*(p*h))+p*h := by
  rw [step,add_mul,add_mul,Nat.sub_mul,Nat.sub_mul,mul_assoc]
  omega

def Position (m s z : ℕ) (X Y T : State Ω k) :=
  meet X T+s = m+z ∧ meet Y T+z = m+2*s

theorem Position.external (d : apart X Y) (hk : k = 3*m) (e : Position m s z X Y T) :
    (T.val \ (X.val ∪ Y.val)).card + s = m := by
  have a := card_sdiff_add_card_inter T.val (X.val ∪ Y.val)
  rw [T.property,join_count _ d,← meet,← meet,meet_comm T X,meet_comm T Y] at a
  obtain ⟨l,r⟩ := e
  omega

theorem Position.move [Fintype Ω] (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : apart X Y) (e : Position m (s+p*h) (z+a*h) X Y T) (v : z ≤ 3*s) :
    ∃ U, Position m s z X Y U ∧ gap T U = step p a*h := by
  have u := e.external d hk
  obtain ⟨l,r⟩ := e
  obtain ⟨U,g,f,w⟩ := arrange d T
    (show (m+z-s)+(m+2*s-z)+(m-s) = k by omega)
    (by rw [Rounded.outside_pair hn hk d]; omega)
  rw [step_eq]
  exact ⟨U,⟨by omega,by omega⟩,by omega⟩

theorem Position.changes {U : State Ω k} (l : a ≤ 3*p)
    (e : Position m (s+p*h) (z+a*h) X Y T) (g : Position m s z X Y U) :
    meet X T+p*h = meet X U+a*h ∧ meet Y T+p*h = meet Y U+(3*p-a)*h := by
  obtain ⟨f,k⟩ := e
  obtain ⟨i,j⟩ := g
  have t := Nat.mul_le_mul_right h l
  rw [Nat.sub_mul,mul_assoc]
  rw [mul_assoc] at t
  omega

end FracDenom.Wide
