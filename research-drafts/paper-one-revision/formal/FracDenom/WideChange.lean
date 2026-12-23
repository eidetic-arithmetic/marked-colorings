/-
One shared length reads a nonnegative integer. A face can
increase or decrease the adjacent overlap by a prescribed
multiple of that same integer, including a zero change.
-/
import FracDenom.WideEqual
import FracDenom.TwinRatio

namespace FracDenom.Wide
open Balance Excess Halves Petal Exchange

variable {p a q r t : ℕ}

def more (q r : ℕ) : Rule :=
  ⟨fun b m X T U => ∃ h, gap T U = q*h ∧ meet X U = meet X T + r*h ∧
    (b = true → h ≤ m ∧ q*h ≤ 2*m)⟩

theorem more_rule (e : q ≤ 2^t) (l : r ≤ q) :
    Sketch (more q r) (1716+402*t) := by
  refine Scheme.grow (by omega) (Scheme.edit ?_
    (path_rule.swap.node equal_rule (Twin.ratio_rule e (l.trans e))))
  intro Ω _ _ k m hn hk X T U
  have a := meet_le X T
  have b := meet_le X U
  constructor
  · rintro ⟨V,g,f,h,d,v,_⟩
    change gap T X = gap T V + gap X V at g
    change gap X U = gap X V at f
    rw [gap_comm T X,v,← f] at g
    unfold gap at g
    exact ⟨h,d,by omega,by simp⟩
  rintro ⟨h,d,f,u⟩
  obtain ⟨w,t⟩ := u rfl
  have g : gap T X = r*h + gap X U := by rw [gap_comm]; unfold gap; omega
  obtain ⟨V,y,z,o⟩ := divide g
  exact ⟨V,(between_iff ..).mp y,o.symm,h,d,z,fun _ => ⟨w,t,(Nat.mul_le_mul_right _ l).trans t⟩⟩

def change (q p a : ℕ) : Rule :=
  ⟨fun b m X T U => ∃ h, gap T U = q*h ∧ meet X T+p*h = meet X U+a*h ∧
    (b = true → h ≤ m ∧ q*h ≤ 2*m)⟩

theorem change_rule (e : q ≤ 2^t) (l : p ≤ q) (f : a ≤ p+q) :
    Sketch (change q p a) (1716+402*t) := by
  rcases le_total a p with s|s
  · refine Scheme.edit ?_ (more_rule e (show p-a ≤ q by omega))
    intro Ω _ _ k m hn hk X T U
    constructor
    · rintro ⟨h,d,g,r⟩
      rw [Nat.sub_mul] at g
      have := Nat.mul_le_mul_right h s
      exact ⟨h,d,by omega,r⟩
    rintro ⟨h,d,g,r⟩
    exact ⟨h,d,by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right h s; omega,r⟩
  refine Scheme.edit ?_ (more_rule e (show a-p ≤ q by omega)).turn
  intro Ω _ _ k m hn hk X T U
  constructor
  · rintro ⟨h,d,g,r⟩
    rw [Nat.sub_mul] at g
    have := Nat.mul_le_mul_right h s
    exact ⟨h,(gap_comm T U).trans d,by omega,r⟩
  rintro ⟨h,d,g,r⟩
  exact ⟨h,(gap_comm U T).trans d,by rw [Nat.sub_mul]; have := Nat.mul_le_mul_right h s; omega,r⟩

end FracDenom.Wide
