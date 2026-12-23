/-
Close the triangle at distance sum 3m. The copied second
list gives the containment test its own face.
-/
import FracDenom.TwinSeed
import FracDenom.RouteDivisor

namespace FracDenom.Twin
open Balance Excess Halves Petal Exchange

def Permit (S : M) (m z : ℕ) := ∃ x y, (x,y) ∈ S ∧ x+y = m ∧ z+x = 2*m

def showPair (S : M) : Rule :=
  ⟨@fun _ _ k _ m X T U => meet T U = k ∧ Permit S m (meet X T)⟩

variable {m z n : ℕ} {S : M}

theorem Permit.cap (g : Permit S m z) : m ≤ z ∧ z ≤ 2*m := by
  obtain ⟨x,y,_,s,e⟩ := g
  omega

theorem start (p : Sketch (run S) n) : Sketch (showPair S) (n+42) := by
  have g := ((p.turn.node blank equal_rule).node Rounded.inside_rule.turn.swap blank).second
    (t := .low 3) (by decide)
  refine Scheme.grow (by omega) (Scheme.edit ?_ g)
  intro Ω _ _ k m hn hk X T U
  have a := meet_le X T
  constructor
  · rintro ⟨c,H,⟨Y,⟨x,y,u,e,f,_⟩,_,r⟩,s,_⟩
    change 3*m ≤ meet T U at c
    have i := meet_le T U
    have t := copy_value X (Y := T) (Z := U) (by omega)
    have w := copy_value H (Y := T) (Z := U) (by omega)
    obtain ⟨d,l⟩ := partition_le hn hk (X := U) (Y := H) (Z := X) s
    have j : meet H U = gap X U := by rw [meet,portion d l,gap_count,gap_comm]
    have b := equal_le hn hk (X := T) (Y := H) (Z := Y) r
    rw [gap_comm T H,gap_comm T Y] at b
    have v := meet_le H U
    unfold gap at *
    exact ⟨by omega,x,y,u,by omega,by omega⟩
  rintro ⟨c,x,y,u,e,f⟩
  have t := copy_value X (Y := T) (Z := U) c.ge
  have z : gap X T = m+x := by unfold gap; omega
  obtain ⟨Y,v⟩ := seed hn hk z e
  obtain ⟨H,d,l,j⟩ := cover_right hn hk X U
  have w := copy_value H (Y := T) (Z := U) c.ge
  have b := v.right
  have g : gap H U = m+y := by unfold gap at *; omega
  have r : gap T H = m+y := by rw [gap_comm,gap,w]; exact g
  exact ⟨show 3*m = meet T U by omega,H,⟨Y,⟨x,y,u,z,b,fun _ => v⟩,trivial,
    equal_fill hn hk (by rw [r,gap_comm T Y,b]) (by omega)⟩,
    Rounded.inside_fill hn hk d l (by rw [gap_count]; omega),trivial⟩

end FracDenom.Twin
