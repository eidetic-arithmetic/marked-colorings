/-
Divide the cone of admissible pairs into three parts. Each is
an integral image of the nonnegative quadrant.
-/
import FracDenom.FanLimit
import FracDenom.WideGraph

namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

def linear (a b : ℕ) : (ℕ × ℕ) →+ (ℕ × ℕ) where
  toFun p := (p.1+p.2,a*p.1+b*p.2)
  map_zero' := by simp
  map_add' p q := by ext <;> simp [mul_add] <;> omega

abbrev low := linear 0 1
abbrev high := linear 3 2
abbrev mid := linear 2 1

variable {S T : M} {a b u v n i : ℕ}

theorem transformed :
    (u,v) ∈ S.map (linear a b) ↔ ∃ x y, (x,y) ∈ S ∧ u = x+y ∧ v = a*x+b*y := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,g,e⟩ := AddSubmonoid.mem_map.mp h
    have := Prod.mk.inj (show (x+y,a*x+b*y) = (u,v) from e)
    exact ⟨x,y,g,this.1.symm,this.2.symm⟩
  rintro ⟨x,y,h,rfl,rfl⟩
  exact AddSubmonoid.mem_map.mpr ⟨(x,y),h,rfl⟩

theorem add_sector :
    (u,v) ∈ T ⊔ S.map (linear a b) ↔
      ∃ s z x y, (s,z) ∈ T ∧ (x,y) ∈ S ∧ u = s+(x+y) ∧ v = z+(a*x+b*y) := by
  constructor
  · rintro h
    obtain ⟨⟨s,z⟩,g,⟨p,q⟩,f,e⟩ := AddSubmonoid.mem_sup.mp h
    obtain ⟨x,y,h,rfl,rfl⟩ := transformed.mp f
    have := Prod.mk.inj (show (s+(x+y),z+(a*x+b*y)) = (u,v) from e)
    exact ⟨s,z,x,y,g,h,this.1.symm,this.2.symm⟩
  rintro ⟨s,z,x,y,g,h,rfl,rfl⟩
  exact AddSubmonoid.mem_sup.mpr ⟨_,g,(x+y,a*x+b*y),transformed.mpr ⟨x,y,h,rfl,rfl⟩,rfl⟩

theorem valid_map (aa : a ≤ 3) (bb : b ≤ 3) (S : M) : Wide.Valid (S.map (linear a b)) := by
  rintro ⟨p,q⟩ h
  obtain ⟨x,y,_,rfl,rfl⟩ := transformed.mp h
  exact (Nat.add_le_add (Nat.mul_le_mul_right x aa) (Nat.mul_le_mul_right y bb)).trans_eq
    (mul_add ..).symm

theorem valid_sup (l : Wide.Valid S) (r : Wide.Valid T) : Wide.Valid (S ⊔ T) := by
  intro u h
  obtain ⟨x,a,y,b,rfl⟩ := AddSubmonoid.mem_sup.mp h
  exact (Nat.add_le_add (l _ a) (r _ b)).trans_eq (mul_add ..).symm

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k m s z x y q : ℕ}
    {X Y A : State Ω k}

theorem advance (hn : Fintype.card Ω = 8*m) (hk : k = 3*m)
    (d : apart X Y) (e : Wide.Position m (s+(x+y)) (z+q) X Y A) (v : z ≤ 3*s)
    (l : q = y ∨ q = 3*x+2*y) :
    ∃ B, Wide.Position m s z X Y B ∧ gap A B = x+y+x ∧ x+y ≤ m := by
  have g := e.external d hk
  obtain ⟨B,h,f⟩ := Wide.Position.move (p := x+y) (a := q) (h := 1) hn hk d
    (s := s) (z := z) (by simpa using e) v
  rw [mul_one,Wide.step] at f
  exact ⟨B,h,by omega,by omega⟩

end FracDenom.Fan
