/-
Both coefficient digits and all three possible shifts. Counts
are recorded with their m places included. The digit h selects
the excess of the input over m and i is the constant in units of m.
-/
import FracDenom.CeilSubtract

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m a b n i h v : ℕ}
    {X Y Z : State Ω k} {P : Rule}

def Valid (h i : ℕ) := h ≤ 1 ∧ i ≤ 2 ∧ 1 ≤ h+i

theorem cases_digit (d : Valid h i) :
    (h = 0 ∧ i = 1) ∨ (h = 0 ∧ i = 2) ∨ (h = 1 ∧ i = 0) ∨
    (h = 1 ∧ i = 1) ∨ (h = 1 ∧ i = 2) := by unfold Valid at d; omega

def calcRule (h i : ℕ) (P : Rule) :=
  via (match h,i with
       | 0,1 => P
       | 0,_ => via P lift
       | _,0 => takeAway P
       | _,1 => takeAway (via P lift)
       | _,_ => via (takeAway (via P lift)) lift) mid

theorem calc_rule (d : Valid h i) (p : Sketch P n) :
    Sketch (calcRule h i P) (n+90) := by
  rcases cases_digit d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (round_rule p).grow (by omega)
  · exact (round_rule (plus_rule p)).grow (by omega)
  · exact (round_rule (away_rule p)).grow (by omega)
  · exact (round_rule (away_rule (plus_rule p))).grow (by omega)
  exact round_rule (plus_rule (away_rule (plus_rule p)))

theorem calc_le (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : Valid h i) (e : m+a ≤ meet X Y) (s : (calcRule h i P).holds false m X Y Z) :
    ∃ V U, m+a ≤ meet X V ∧ P.holds false m X V U ∧
      meet X U+h*a+i*m ≤ 2*meet X Z := by
  obtain ⟨W,f,g⟩ := round_le hn hk s
  rcases cases_digit d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨Y,W,e,f,by omega⟩
  · obtain ⟨U,t,r⟩ := plus_le (P := P) hn hk f
    exact ⟨Y,U,e,t,by omega⟩
  · obtain ⟨V,U,l,t,r⟩ := away_le (P := P) hn hk f e
    exact ⟨V,U,l,t,by omega⟩
  · obtain ⟨V,W',l,t,r⟩ := away_le (P := via P lift) hn hk f e
    obtain ⟨U,j,y⟩ := plus_le hn hk t
    exact ⟨V,U,l,j,by omega⟩
  obtain ⟨W',f',g'⟩ := plus_le (P := takeAway (via P lift)) hn hk f
  obtain ⟨V,W'',l,t,r⟩ := away_le hn hk f' e
  obtain ⟨U,j,y⟩ := plus_le hn hk t
  exact ⟨V,U,l,j,by omega⟩

end FracDenom.Rounded
