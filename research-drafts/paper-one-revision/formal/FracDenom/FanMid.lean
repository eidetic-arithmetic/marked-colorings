/-
Read the two amounts directly in the middle third. Subtract
one distance after complementing the other in the full list size.
-/
import FracDenom.FanCap
import FracDenom.FanOuter

namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {Ω : Type} [DecidableEq Ω] {k : ℕ} {W D T : State Ω k}
    {S U V : M} {n i j : ℕ}

theorem across (a : apart W D) (b : T.val ⊆ W.val ∪ D.val) :
    gap T W + gap D T = k := by
  have u := (between_iff W D T).mp ⟨by
    rw [Finset.disjoint_iff_inter_eq_empty.mp a]; simp,b⟩
  have g : gap W D = k := by
    rw [gap,meet,Finset.disjoint_iff_inter_eq_empty.mp a]; simp
  rw [gap_comm T W,← u,g]

theorem Test.mid (p : Test (amount S) n) : Sketch (Wide.run (S.map Fan.mid)) (n+1259) := by
  have first := (((Wide.cover_rule.swap.turn.first (t := .low 1) (by decide)).first
    (t := .high 1) (by decide)).second (t := .low 2) (by decide)).second (t := .high 2) (by decide)
  have copy := (blank.first (t := .low 1) (by decide)).first (t := .high 1) (by decide)
  have second := copy.node (Scheme.turn (p.minus true)) Wide.cover_rule.swap
  refine Scheme.grow (by omega) (Scheme.edit ?_ (first.node second.turn Wide.path_rule))
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨W,⟨u,v,a,b,_⟩,⟨D,⟨c,d,_⟩,⟨s,f,⟨x,y,g,o,t,_⟩,_⟩,h,w⟩,e⟩
    change meet Y W ≤ 2*m at u
    change 2*m ≤ meet Y W at v
    change meet X W ≤ 1*m at a
    change 1*m ≤ meet X W at b
    change meet X D ≤ 1*m at c
    change 1*m ≤ meet X D at d
    change gap Y T = gap Y W + gap T W at e
    have := across h w
    have := gap_add Y W
    have := gap_add X D
    have := gap_add Y T
    have := gap_add X T
    exact ⟨x+y,2*x+y,transformed.mpr ⟨x,y,g,rfl,by omega⟩,⟨by omega,by omega⟩,by simp⟩
  rintro ⟨s,z,f,t,d⟩
  obtain ⟨x,y,g,rfl,rfl⟩ := transformed.mp f
  have a := t.external (d rfl) hk
  obtain ⟨l,r⟩ := t
  obtain ⟨W,b,u,v,e⟩ := bridge (x := x) (y := y) hk (d rfl)
    (T := T) (by omega) (by omega) (by omega)
  have := gap_add Y W
  have := gap_add Y T
  have := gap_add X T
  obtain ⟨D,h,z,c⟩ := flip hn hk u (T := T) (by omega)
  have := across h z
  have := gap_add X D
  refine ⟨W,⟨v,v.symm,show meet X W = 1*m by omega,show 1*m = meet X W by omega,
    d rfl,b⟩,⟨D,⟨show meet X D = 1*m by omega,show 1*m = meet X D by omega,trivial⟩,
    ⟨x+y,by omega,⟨x,y,g,by omega,rfl,fun _ => by omega⟩,fun _ => ?_⟩,h,z⟩,e⟩
  simp [zone]
  omega

def combine (S U V : M) := S.map mid ⊔ U.map high ⊔ V.map low

theorem combine_valid (S U V : M) : Wide.Valid (combine S U V) :=
  valid_sup (valid_sup (valid_map (by decide) (by decide) S)
    (valid_map (by decide) (by decide) U)) (valid_map (by decide) (by decide) V)

theorem Test.combine (p : Test (amount S) n) (q : Test (amount U) i) (r : Test (amount V) j) :
    Sketch (Wide.run (Fan.combine S U V)) (n+i+j+5965) := by
  have h := valid_map (a := 2) (b := 1) (by decide) (by decide) S
  exact Scheme.grow (by omega) (r.low (valid_sup h (valid_map (by decide) (by decide) U))
    (q.high h p.mid))

end FracDenom.Fan
