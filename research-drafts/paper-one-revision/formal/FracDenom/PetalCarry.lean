/-
The input comparison is active at the high count 2m-j.
Every rule returns a lower bound between m and 2m-j.
The number a is one less than the requested denominator.
-/
import FracDenom.PetalTop

namespace FracDenom.Petal
open Balance Excess Halves

variable {Ω : Type} [DecidableEq Ω] {m k j a b r n : ℕ}
    {X Y Z : State Ω k}

def carry (a b : ℕ) : Rule :=
  ⟨fun s m X Y Z => if s then
    ∃ j, m = (a+1)*j ∧ meet X Y = m+a*j ∧ meet X Z = m+b*j
  else
    ∀ j, m = (a+1)*j → m+a*j ≤ meet X Y → m+b*j ≤ meet X Z⟩

theorem offset (a j : ℕ) : (a+1)*j = a*j+j := by ring

theorem start (a : ℕ) : Sketch (carry a 0) 1 := by
  refine Scheme.edit ?_ (blank.first (t := .low 1) (by decide))
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨g,_⟩ j rfl _
    have s : 1*((a+1)*j) ≤ meet X Z := g
    simpa using s
  rintro ⟨j,_,_,s⟩
  exact ⟨show 1*m = meet X Z by omega,trivial⟩

theorem last (a : ℕ) : Sketch (carry a a) 23 := by
  refine Scheme.edit ?_ line_rule
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · rintro ⟨g,_⟩ j rfl t
    exact t.trans g
  rintro ⟨j,h,u,v⟩
  have := offset a j
  exact ⟨u.trans v.symm,fun _ => by omega⟩

theorem digit_small (p : Sketch (carry a (2*b)) n) (hb : 2*b ≤ a) :
    Sketch (carry a b) (n+40) := by
  refine Scheme.edit ?_ (skip_rule p)
  intro Ω _ _ k m hn hk X Y Z
  constructor
  · intro h j e u
    obtain ⟨U,g,q⟩ := skip_le hn hk h
    have := g j e u
    rw [mul_assoc] at this
    omega
  rintro ⟨j,e,u,v⟩
  have hb' := Nat.mul_le_mul_right j hb
  have := offset a j
  rw [mul_assoc] at hb'
  apply skip_fill hn hk (y := m+2*b*j) (by rw [mul_assoc]; omega) (by rw [mul_assoc]; omega)
  exact fun _ f => ⟨j,e,u,f⟩

theorem digit_large (p : Sketch (carry a r) n) (he : a+r = 2*b) (hb : b ≤ a) :
    Sketch (carry a b) (n+40) := by
  refine Scheme.edit ?_ ((mean_rule p).grow (by omega))
  intro Ω _ _ k m hn hk X Y Z
  have e (j : ℕ) : a*j+r*j = 2*(b*j) := by rw [← add_mul,he,mul_assoc]
  constructor
  · intro h j hm u
    obtain ⟨U,g,q⟩ := mean_le hn hk h
    rw [meet_comm Y X] at q
    have := g j hm ((meet_comm Y X).symm ▸ u)
    have := e j
    omega
  rintro ⟨j,hm,u,v⟩
  have := offset a j
  have hu := Nat.mul_le_mul_right j hb
  have h := e j
  have uy := (meet_comm Y X).trans u
  apply mean_fill hn hk (y := m+r*j) (by omega) (by omega) (by omega) uy v
  exact fun _ f => ⟨j,hm,uy,f⟩

end FracDenom.Petal
