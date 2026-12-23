/-
A remainder description of an affine function of a count.
The target argument a is floor(pm/q). Its error is less than
one, so the ceiling of each partial result lies in [0,m].
-/
import FracDenom.CeilStepFill

namespace FracDenom.Rounded

variable {p q B c r m a b v i h r' : ℕ}

def Due (p q B c r m a x : ℕ) : Prop :=
  B*r*m+c*q*a+B*q*m ≤ B*q*x+c*p*m

def Round (p q B c r m a v : ℕ) : Prop :=
  B*r*m+c*q*a ≤ B*q*v+c*p*m ∧ B*q*v+c*p*m < B*r*m+c*q*a+B*q

def AtFloor (p q m a : ℕ) := q*a ≤ p*m ∧ p*m < q*a+q

theorem least {d x y : ℕ} (hy : y < x+d) (hx : x ≤ d*m+y) :
    ∃ v ≤ m, x ≤ d*v+y ∧ d*v+y < x+d := by
  have e : ∃ v, x ≤ d*v+y := ⟨_,hx⟩
  refine ⟨Nat.find e,Nat.find_min' e hx,Nat.find_spec e,?_⟩
  by_cases h : Nat.find e = 0
  · simpa [h]
  have g := Nat.find_min e (show Nat.find e-1 < Nat.find e by omega)
  have t : d*(Nat.find e-1) + d = d*Nat.find e := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

theorem exists_round (hq : 0 < q) (hc : c < B) (hr : r < q) (f : AtFloor p q m a) :
    ∃ v ≤ m, Round p q B c r m a v := by
  apply least
  · have e := Nat.mul_lt_mul_of_pos_right hc hq
    linarith only [e,Nat.mul_le_mul_left c f.2.le,Nat.zero_le (B*r*m)]
  linarith only [Nat.mul_le_mul_left (B*m) hr.le,Nat.mul_le_mul_left c f.1]

theorem due_step {u z : ℕ} (s : r+i*q+h*p = 2*r'+q)
    (x : Due p q B c r m a u) (y : u+h*a+i*m ≤ 2*z) :
    Due p q (2*B) (c+h*B) r' m a z := by
  unfold Due at *
  linarith only [x,Nat.mul_le_mul_left (B*q) y,congrArg (B*m * ·) s]

theorem round_step (s : r+i*q+h*p = 2*r'+q)
    (x : Round p q B c r m a b) (y : Round p q (2*B) (c+h*B) r' m a v) :
    b+h*a+i*m ≤ 2*v+m ∧ 2*v+m ≤ b+h*a+i*m+1 := by
  have e₁ := congrArg (B*m * ·) s
  constructor
  · by_contra! g
    linarith only [x.2,y.1,e₁,Nat.mul_le_mul_left (B*q) g]
  by_contra! g
  linarith only [x.1,y.2,e₁,Nat.mul_le_mul_left (B*q) g]

end FracDenom.Rounded
