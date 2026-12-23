/-
A single nonzero generator. The exchange seen by the two
faces determines the same multiplier, regardless of the signs.
-/
import FracDenom.WideMove
import FracDenom.TwinStep

namespace FracDenom.Wide
open Balance Halves Excess Petal Exchange

abbrev M := AddSubmonoid (ℕ × ℕ)

def Valid (S : M) := ∀ u ∈ S, u.2 ≤ 3*u.1

def run (S : M) : Rule :=
  ⟨fun b m X Y T => ∃ s z, (s,z) ∈ S ∧ Position m s z X Y T ∧ (b = true → apart X Y)⟩

variable {S : M} {p a t n : ℕ}

theorem empty : Sketch (run ⊥) 4 := by
  have g := (((blank.first (t := .low 1) (by decide)).first (t := .high 1)
    (by decide)).second (t := .low 1) (by decide)).second (t := .high 1) (by decide)
  refine Scheme.edit ?_ g
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨h,g,f,e,_⟩
    change meet Y T ≤ 1*m at h
    change 1*m ≤ meet Y T at g
    change meet X T ≤ 1*m at f
    change 1*m ≤ meet X T at e
    exact ⟨0,0,AddSubmonoid.zero_mem _,⟨by omega,by omega⟩,by simp⟩
  rintro ⟨s,z,u,⟨l,r⟩,_⟩
  have e : (s,z) = (0,0) := AddSubmonoid.mem_bot.mp u
  simp only [Prod.mk.injEq] at e
  exact ⟨show meet Y T = 1*m by omega,show 1*m = meet Y T by omega,
    show meet X T = 1*m by omega,show 1*m = meet X T by omega,trivial⟩

theorem advance (d : Sketch (run S) n) (v : Valid S) (hp : 0 < p) (l : a ≤ 3*p)
    (e : p ≤ 2^t) : Sketch (run (S ⊔ AddSubmonoid.closure {(p,a)})) (n+4237+804*t) := by
  obtain ⟨u,b,j,o⟩ := cost l
  have ep : step p a ≤ 2^(t+1) := by rw [pow_succ']; omega
  have g := d.node (change_rule ep u j) (change_rule ep u o)
  refine Scheme.grow (by omega) (Scheme.edit ?_ g)
  intro Ω _ _ k m hn hk X Y T
  constructor
  · rintro ⟨U,⟨s,z,r,⟨f,g⟩,_⟩,⟨h,a₁,a₂,_⟩,i,b₁,b₂,_⟩
    obtain rfl := Nat.eq_of_mul_eq_mul_left (hp.trans_le u) (a₁.symm.trans b₁)
    have w := Nat.mul_le_mul_right h l
    rw [Nat.sub_mul,mul_assoc] at b₂
    rw [mul_assoc] at w
    exact ⟨s+p*h,z+a*h,(Twin.member _ _).mpr ⟨s,z,h,r,rfl,rfl⟩,⟨by omega,by omega⟩,by simp⟩
  rintro ⟨u₀,v₀,H,f,ha⟩
  obtain ⟨s,z,h,r,rfl,rfl⟩ := (Twin.member _ _).mp H
  have w := f.external (ha rfl) hk
  obtain ⟨U,y,g⟩ := f.move hn hk (ha rfl) (v (s,z) r)
  obtain ⟨l₁,l₂⟩ := f.changes l y
  have h₁ : h ≤ m := (Nat.le_mul_of_pos_left h hp).trans (by omega)
  have h₂ : step p a*h ≤ 2*m := (Nat.mul_le_mul_right h b).trans
    (by rw [mul_assoc]; omega)
  exact ⟨U,⟨s,z,r,y,ha⟩,⟨h,g,l₁,fun _ => ⟨h₁,h₂⟩⟩,h,g,l₂,fun _ => ⟨h₁,h₂⟩⟩

end FracDenom.Wide
