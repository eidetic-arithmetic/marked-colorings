/-
Each outer sector changes the two overlaps with opposite signs.
One change is the full length of the exchange.
-/
import FracDenom.FanSectors

namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

variable {S T : M} {n i : ℕ}

theorem Test.low (p : Test (amount S) i) (v : Wide.Valid T)
    (q : Sketch (Wide.run T) n) : Sketch (Wide.run (T ⊔ S.map Fan.low)) (n+i+2353) := by
  refine Scheme.grow (by omega) (Scheme.edit ?_ (q.node p.outer Wide.path_rule.turn))
  intro Ω _ _ k m hn hk X Y A
  constructor
  · rintro ⟨B,⟨s,z,g,⟨a,b⟩,_⟩,⟨x,y,h,u,t,_⟩,e⟩
    change gap Y B = gap Y A + gap B A at e
    rw [gap_comm B A] at e
    have := gap_add X A
    have := gap_add Y A
    have := gap_add X B
    have := gap_add Y B
    exact ⟨s+(x+y),z+y,add_sector.mpr ⟨s,z,x,y,g,h,rfl,by omega⟩,
      ⟨by omega,by omega⟩,by simp⟩
  rintro ⟨i,j,f,t,d⟩
  obtain ⟨s,z,x,y,g,h,rfl,e⟩ := add_sector.mp f
  rw [show j = z+y by omega] at t
  obtain ⟨B,r,u,l⟩ := advance (x := x) (y := y) hn hk (d rfl) t (v _ g) (.inl rfl)
  obtain ⟨a,b⟩ := r
  obtain ⟨i,j⟩ := t
  have := gap_add X A
  have := gap_add Y A
  have := gap_add X B
  have := gap_add Y B
  exact ⟨B,⟨s,z,g,⟨a,b⟩,d⟩,⟨x,y,h,by omega,u,fun _ => l⟩,
    show gap Y B = gap Y A + gap B A by rw [gap_comm B A]; omega⟩

theorem Test.high (p : Test (amount S) i) (v : Wide.Valid T)
    (q : Sketch (Wide.run T) n) : Sketch (Wide.run (T ⊔ S.map Fan.high)) (n+i+2353) := by
  refine Scheme.grow (by omega) (Scheme.edit ?_ (q.node Wide.path_rule.turn p.outer))
  intro Ω _ _ k m hn hk X Y A
  constructor
  · rintro ⟨B,⟨s,z,g,⟨a,b⟩,_⟩,e,⟨x,y,h,u,t,_⟩⟩
    change gap X B = gap X A + gap B A at e
    rw [gap_comm B A] at e
    have := gap_add X A
    have := gap_add Y A
    have := gap_add X B
    have := gap_add Y B
    exact ⟨s+(x+y),z+(3*x+2*y),add_sector.mpr ⟨s,z,x,y,g,h,rfl,rfl⟩,
      ⟨by omega,by omega⟩,by simp⟩
  rintro ⟨i,j,f,t,d⟩
  obtain ⟨s,z,x,y,g,h,rfl,rfl⟩ := add_sector.mp f
  obtain ⟨B,r,u,l⟩ := advance (x := x) (y := y) hn hk (d rfl) t (v _ g) (.inr rfl)
  obtain ⟨a,b⟩ := r
  obtain ⟨i,j⟩ := t
  have := gap_add X A
  have := gap_add Y A
  have := gap_add X B
  have := gap_add Y B
  exact ⟨B,⟨s,z,g,⟨a,b⟩,d⟩,show gap X B = gap X A + gap B A by rw [gap_comm B A]; omega,
    x,y,h,by omega,u,fun _ => l⟩

end FracDenom.Fan
