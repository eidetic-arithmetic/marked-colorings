/-
At the negative digit the intermediate count can fall one
below m. Allocate that place before averaging. Elsewhere the
second input of the average supplies it.
-/
import FracDenom.CeilStep

namespace FracDenom.Rounded
open Balance Excess Halves Petal

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] {k m a b i h v : ℕ}
    {X Y Z : State Ω k} {P : Rule}

theorem calc_fill (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : Valid h i) (ha : a ≤ m) (hb : b ≤ m) (hv : v ≤ m)
    (e : meet X Y = m+a) (t : meet X Z = m+v)
    (g : b+h*a+i*m ≤ 2*v+m ∧ 2*v+m ≤ b+h*a+i*m+1)
    (p : ∀ U, meet X U = m+b → P.holds true m X Y U) :
    (calcRule h i P).holds true m X Y Z := by
  have hz : m ≤ meet X Z ∧ meet X Z ≤ 2*m := by omega
  have f := plus_fill hn hk (by omega : m ≤ m+b ∧ m+b ≤ 2*m) p
  rcases cases_digit d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · obtain ⟨U,u⟩ := Petal.choose (by omega : 2*k ≤ Fintype.card Ω) X
      (show m+b ≤ k by omega)
    exact round_fill (P := P) (u := m+b) hn hk hz (by omega) (by omega) ⟨U,u,p _ u⟩
  · obtain ⟨U,u⟩ := Petal.choose (by omega : 2*k ≤ Fintype.card Ω) X
      (show m+b+m ≤ k by omega)
    exact round_fill (P := via P lift) (u := m+b+m) hn hk hz (by omega) (by omega)
      ⟨U,u,f _ u⟩
  · exact round_fill hn hk hz (u := m+2*v) (by omega) (by omega)
      (away_fill hn hk ha e (by omega) (by omega) p)
  · exact round_fill hn hk hz (u := m+a+b) (by omega) (by omega)
      (away_fill hn hk ha e (by omega) (by omega) f)
  obtain ⟨U,u,r⟩ := away_fill (w := m+a+b) hn hk ha e (by omega) (by omega) f
  obtain ⟨W,w,j⟩ := lift_right hn hk X U (by omega)
  exact round_fill (P := via (takeAway (via P lift)) lift) (u := m+a+b+m)
    hn hk hz (by omega) (by omega) ⟨W,by omega,U,r,j,trivial⟩

end FracDenom.Rounded
