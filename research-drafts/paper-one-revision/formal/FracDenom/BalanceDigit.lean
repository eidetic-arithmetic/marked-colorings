/-
The recurrence on a signed coefficient. Work backwards from a
specified integral output. No divisions of intermediate counts
or changes of alphabet are needed.
-/
import FracDenom.BalanceCore

namespace FracDenom.Balance

variable {B d r : ℤ} {x y z v i m : ℕ}

def slack (B d r : ℤ) (m : ℕ) (x y : ℤ) : ℤ :=
  B*(y - 32*m) - d*(x - 32*m) - 2*r*m

def band (m x : ℕ) := 31*m ≤ x ∧ x ≤ 33*m

theorem digit_le (hB : 0 < B)
    (h : 0 ≤ slack B d r m x y) (h₁ : x+y ≤ 2*z+56*m)
    (h₂ : z+(28+i)*m ≤ v) :
    0 ≤ slack (2*B) (B+d) (r+B*i) m x v := by
  have e : (x:ℤ)+y ≤ 2*z+56*m := by exact_mod_cast h₁
  have f : (z:ℤ)+(28+i)*m ≤ v := by exact_mod_cast h₂
  unfold slack at *
  linarith only [h,mul_le_mul_of_nonneg_left e hB.le,mul_le_mul_of_nonneg_left f hB.le]

theorem narrow {Y : ℤ} (hB : 0 < B) (hd : -B ≤ d ∧ d ≤ B)
    (hr : 0 ≤ r ∧ r < B) (hx : band m x) (h : slack B d r m x Y = 0) :
    29*(m:ℤ) ≤ Y ∧ Y ≤ 35*m := by
  have he : |(x:ℤ) - 32*m| ≤ (m:ℤ) := by rw [abs_le]; unfold band at hx; omega
  have hq : |d| ≤ B := abs_le.mpr hd
  have hu := mul_le_mul hq he (abs_nonneg _) hB.le
  rw [← abs_mul,abs_le] at hu
  have hl := mul_nonneg hr.1 (Int.natCast_nonneg m)
  have hh := mul_le_mul_of_nonneg_right hr.2.le (Int.natCast_nonneg m)
  unfold slack at h
  constructor
  · apply le_of_mul_le_mul_left _ hB
    linarith
  apply le_of_mul_le_mul_left _ hB
  linarith

theorem digit_eq (hB : 0 < B) (hd : -B ≤ d ∧ d ≤ B) (hr : 0 ≤ r ∧ r < B)
    (hx : band m x) (h : slack (2*B) (B+d) (r+B*i) m x v = 0) :
    ∃ y z : ℕ, slack B d r m x y = 0 ∧ 28*m ≤ y ∧ y ≤ 36*m ∧
      x+y = 2*z+56*m ∧ 2*m ≤ z ∧ z ≤ 6*m ∧ z+(28+i)*m = v := by
  let Z := (v:ℤ) - (28+i)*m
  let Y := 2*Z + 56*m - x
  have hy : slack B d r m x Y = 0 := by
    unfold slack Y Z at *
    linarith
  have hrange := narrow hB hd hr hx hy
  unfold band at hx
  have hz : 2*(m:ℤ) ≤ Z ∧ Z ≤ 6*m := by unfold Y at hrange; omega
  refine ⟨Y.toNat,Z.toNat,by rwa [Int.toNat_of_nonneg (by omega)],?_,?_,?_,?_,?_,?_⟩
  all_goals
    have he : Y = 2*Z+56*m-x := rfl
    have hf : Z + ((28+i)*m : ℕ) = (v:ℤ) := by unfold Z; push_cast; ring
    omega

end FracDenom.Balance
