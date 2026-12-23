/-
Double the value while keeping the number of terms, then
optionally add that number. All represented generators get
the same binary digit without copying the old test.
-/
import FracDenom.CoinTest

namespace FracDenom.Coins
open Balance Excess Halves Petal Exchange

def digit (b : ℕ) : (ℕ × ℕ) →+ (ℕ × ℕ) where
  toFun u := (2*u.1+b*u.2,u.2)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]; omega

variable {S : M} {n t x b : ℕ}

theorem digit_iff : (t,x) ∈ S.map (digit b) ↔ ∃ i, (i,x) ∈ S ∧ t = 2*i+b*x := by
  rw [AddSubmonoid.mem_map]
  constructor
  · rintro ⟨⟨i,y⟩,h,e⟩
    change (2*i+b*y,y) = (t,x) at e
    obtain ⟨f,rfl⟩ := Prod.mk.inj e
    exact ⟨i,h,f.symm⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨(i,x),h,rfl⟩

theorem Checks.dup (p : Checks S n) : Checks (S.map (digit 0)) (n+152) := by
  refine ⟨?_,?_⟩
  · have c := p.plan.node Twin.equal_rule (Twin.times_succ Twin.times_one).turn
    refine Scheme.grow (by omega) (Scheme.edit ?_ c)
    intro Ω _ _ k m hn hk X A B
    constructor
    · rintro ⟨C,⟨x,u,e,_⟩,v,g,_⟩
      have h := Twin.equal_le hn hk v
      change gap A B = (1+1)*gap A C at g
      exact ⟨x,digit_iff.mpr ⟨_,u,by omega⟩,by omega,by simp⟩
    rintro ⟨x,w,e,j⟩
    obtain ⟨i,f,g⟩ := digit_iff.mp w
    have l := p.le i x f
    obtain ⟨C,u,v,a,_,b,d⟩ := (j rfl).split (i := i) (j := i)
      (x := x) (y := 0) (by omega) (by omega) l (Nat.zero_le _)
    have t := (j rfl).len
    have r := v.high
    exact ⟨C,⟨x,by rwa [a],b,fun _ => u⟩,Twin.equal_fill hn hk (by omega) (by omega),
      show gap A B = (1+1)*gap A C by omega,fun _ => by omega⟩
  intro t x h
  obtain ⟨i,f,g⟩ := digit_iff.mp h
  have := p.le i x f
  omega

theorem Checks.odd (p : Checks S n) : Checks (S.map (digit 1)) (n+656) := by
  refine ⟨?_,?_⟩
  · have inner := regular_rule.node p.dup.plan.turn Wide.path_rule
    have c := inner.node regular_rule Wide.path_rule.turn
    refine Scheme.grow (by omega) (Scheme.edit ?_ c)
    intro Ω _ _ k m hn hk X A B
    constructor
    · rintro ⟨D,⟨E,⟨a,b,_⟩,⟨x,u,e,_⟩,g⟩,⟨c,d,_⟩,h⟩
      change gap A D = gap A E + gap D E at g
      change gap A D = gap A B + gap D B at h
      rw [gap_comm D E] at g
      rw [gap_comm D B] at h
      obtain ⟨i,t,r⟩ := digit_iff.mp u
      exact ⟨x,digit_iff.mpr ⟨i,t,by omega⟩,by omega,by simp⟩
    rintro ⟨x,w,e,j⟩
    obtain ⟨i,f,g⟩ := digit_iff.mp w
    have l := p.le i x f
    obtain ⟨D,E,r,a,b,c,d,u,v⟩ := (j rfl).shear hn hk e (by omega)
    exact ⟨D,⟨E,b,⟨x,digit_iff.mpr ⟨i,f,by omega⟩,v,fun _ => r⟩,d⟩,a,c⟩
  intro t x h
  obtain ⟨i,f,g⟩ := digit_iff.mp h
  omega

end FracDenom.Coins
