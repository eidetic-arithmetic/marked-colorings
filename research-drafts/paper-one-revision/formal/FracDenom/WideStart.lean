/-
Use the copy of the visible list to close the two counts
at the full scale. This includes both endpoints of the strip.
-/
import FracDenom.WideChain
import FracDenom.PairHost
import FracDenom.RouteDivisor

open Finset
namespace FracDenom.Wide
open Balance Excess Halves Petal Exchange

def rows (S : M) : PairTable.Table := fun m z => (m,z) ∈ S

theorem start {S : M} {n : ℕ} (p : Sketch (run S) n) :
    Sketch (PairTable.front (rows S)) (n+151) := by
  have g := (p.turn.node cover_rule.swap blank).second (t := .low 3) (by decide)
  refine Scheme.grow (by omega) (Scheme.edit ?_ g)
  intro Ω _ _ k m hn hk X T U
  constructor
  · rintro ⟨c,Y,⟨s,z,r,⟨l,f⟩,_⟩,⟨d,u⟩,_⟩
    change 3*m ≤ meet T U at c
    have a := meet_le T U
    have x := copy_value X (Y := T) (Z := U) (by omega)
    have y := copy_value Y (Y := T) (Z := U) (by omega)
    change apart X Y at d
    change U.val ⊆ X.val ∪ Y.val at u
    have h : meet X U + meet Y U = k := by
      rw [meet_comm X U,meet_comm Y U,meet,meet,← join_count _ d,inter_eq_left.mpr u,U.property]
    have e : s = m := by omega
    have v : z = meet X T := by omega
    exact ⟨by omega,show (m,meet X T) ∈ S by rwa [← e,← v]⟩
  rintro ⟨c,g⟩
  obtain ⟨Y,d,u,e⟩ := Twin.cover_right hn hk X U
  have x := copy_value X (Y := T) (Z := U) c.ge
  have y := copy_value Y (Y := T) (Z := U) c.ge
  have h := meet_le X U
  unfold gap at e
  have f := sym _ _ d
  exact ⟨show 3*m = meet T U by omega,Y,
    ⟨m,meet X T,g,⟨by omega,by omega⟩,fun _ => f⟩,
    ⟨f,show U.val ⊆ X.val ∪ Y.val by rwa [union_comm]⟩,trivial⟩

end FracDenom.Wide
