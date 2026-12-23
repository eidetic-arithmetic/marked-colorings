/-
Small sets of amounts can be tested one generator at a time.
We also use this at large weights and along the diagonal.
-/
import FracDenom.FanScore
import FracDenom.WideChange
import FracDenom.RouteDivisor

open Finset
namespace FracDenom.Fan
open Balance Excess Halves Petal Exchange Coins

def span (T : Finset Pair) : M := AddSubmonoid.closure (T : Set Pair)
def unit (d : ℕ) := 2300+402*d

variable {a b x y i d n r : ℕ} {T : Finset Pair}

theorem empty : Test (amount ⊥) 1 := by
  refine Scheme.edit ?_ (blank.second (t := .low 3) (by decide))
  intro Ω _ _ k m hn hk X A B
  constructor
  · rintro ⟨e,_⟩
    change 3*m ≤ meet A B at e
    have := copy_value X (Y := A) (Z := B) (by omega)
    exact ⟨0,0,AddSubmonoid.zero_mem _,by unfold gap; omega,by unfold gap; omega,by simp⟩
  rintro ⟨x,y,v,_,w,_⟩
  have z : (x,y) = (0,0) := AddSubmonoid.mem_bot.mp v
  simp only [Prod.mk.injEq] at z
  have := gap_add A B
  exact ⟨show 3*m = meet A B by omega,trivial⟩

theorem multiple : (x,y) ∈ AddSubmonoid.closure {(a,b)} ↔
    ∃ h, x = a*h ∧ y = b*h := by
  rw [AddSubmonoid.mem_closure_singleton]
  constructor
  · rintro ⟨h,e⟩
    exact ⟨h,by simpa [mul_comm] using congrArg Prod.fst e.symm,
      by simpa [mul_comm] using congrArg Prod.snd e.symm⟩
  rintro ⟨h,rfl,rfl⟩
  exact ⟨h,Prod.ext (by simp [mul_comm]) (by simp [mul_comm])⟩

theorem ray (l : a+b ≤ 2^i) :
    Test (amount (AddSubmonoid.closure {(a,b)})) (1716+402*i) := by
  refine Scheme.edit ?_ (Wide.more_rule l (Nat.le_add_right a b))
  intro Ω _ _ k m hn hk X A B
  have := gap_add X A
  have := gap_add X B
  constructor
  · rintro ⟨t,e,h,_⟩
    exact ⟨a*t,b*t,multiple.mpr ⟨t,rfl,rfl⟩,by omega,by rwa [add_mul] at e,by simp⟩
  rintro ⟨x,y,v,e,g,u⟩
  obtain ⟨t,rfl,rfl⟩ := multiple.mp v
  have w := u rfl
  rw [← add_mul] at g
  by_cases p : 0 < a+b
  · have := Nat.le_mul_of_pos_left t p
    exact ⟨t,g,by omega,fun _ => by omega⟩
  have f : a = 0 := by omega
  have j : b = 0 := by omega
  subst a; subst b
  simp only [zero_mul,add_zero] at e g
  exact ⟨0,by simpa using g,by simpa using (show meet X B = meet X A by omega),
    fun _ => by simp⟩

theorem group (e : ∀ u ∈ T, u.1+u.2 ≤ 2^(i+1)) :
    Test (amount (span T)) (1+unit i * #T) := by
  unfold span
  induction T using Finset.induction_on with
  | empty => simpa using empty
  | @insert p T h ih =>
    obtain ⟨a,b⟩ := p
    have g := ray (a := a) (b := b) (e _ (mem_insert_self _ _))
    have f := ih fun u t => e _ (mem_insert_of_mem t)
    rw [card_insert_of_notMem h,mul_add,mul_one,coe_insert,← Set.singleton_union,
      AddSubmonoid.closure_union]
    exact (g.join f).grow (by unfold unit; omega)

theorem cheap {N s : ℕ} (c : #T ≤ N/s)
    (e : ∀ u ∈ T, u.1 ≤ N/s ∧ u.2 ≤ N/s) (d : ℕ) :
    Test (amount (span T)) (1+unit d * #T+402*fee N d s) := by
  have f := Nat.le_pow_clog (by decide : 1 < 2) (N/s)
  apply (group (T := T) (i := Nat.clog 2 (N/s)) (by
    intro u t
    have := e u t
    rw [pow_succ]
    omega)).grow
  have h : unit (Nat.clog 2 (N/s)) ≤ unit d + 402*tail N d s := by
    unfold unit tail
    omega
  have a := Nat.mul_le_mul_right #T h
  rw [add_mul,mul_assoc 402,mul_comm (tail N d s)] at a
  have := Nat.mul_le_mul_right (tail N d s) c
  unfold fee
  omega

end FracDenom.Fan
