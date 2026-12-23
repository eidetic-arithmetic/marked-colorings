/-
Ceilings of rational multiples of m, with the complement and
translation identities needed for pair constraints.
-/
import FracDenom.CeilClose

namespace FracDenom.Rounded

variable {q x y m v c : ℕ}

def height (q x m : ℕ) := (x*m+q-1)/q

theorem height_le (hq : 0 < q) : height q x m ≤ v ↔ x*m ≤ q*v := by
  unfold height
  rw [← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul hq,Nat.succ_mul,mul_comm v]
  omega

theorem height_range (hq : 0 < q) (x m : ℕ) :
    x*m ≤ q*height q x m ∧ q*height q x m < x*m+q := by
  refine ⟨(height_le hq).mp le_rfl,?_⟩
  have g := Nat.mul_div_le (x*m+q-1) q
  unfold height
  omega

theorem height_unique (hq : 0 < q) (h : x*m ≤ q*v) (g : q*v < x*m+q) :
    height q x m = v := by
  refine le_antisymm ((height_le hq).mpr h) (Nat.le_of_mul_le_mul_left ?_ hq)
  have e := (height_range hq x m).1
  by_contra! t
  linarith only [e,g,Nat.mul_le_mul_left q (show height q x m+1 ≤ v by
    by_contra! w
    have := Nat.mul_le_mul_left q (by omega : v ≤ height q x m)
    omega)]

theorem height_const (hq : 0 < q) (c m : ℕ) : height q (c*q) m = c*m :=
  height_unique hq (by rw [mul_right_comm, mul_comm (c*m)]) (by
    rw [mul_right_comm c q m,mul_comm (c*m)]; omega)

theorem height_add (hq : 0 < q) (x m : ℕ) :
    height q (x+q) m = height q x m + m := by
  have g := height_range hq x m
  apply height_unique hq <;> rw [mul_add,add_mul] <;> omega

theorem height_mono (hq : 0 < q) (e : x ≤ y) (m : ℕ) :
    height q x m ≤ height q y m :=
  (height_le hq).mpr ((Nat.mul_le_mul_right m e).trans (height_range hq y m).1)

theorem height_bound (hq : 0 < q) (hx : x ≤ c*q) (m : ℕ) :
    height q x m ≤ c*m := (height_mono hq hx m).trans_eq (height_const hq c m)

theorem height_floor (hq : 0 < q) (hx : q ≤ x) (h : x ≤ 2*q) (m : ℕ) :
    m ≤ height q x m ∧ height q x m ≤ 2*m ∧
    AtFloor (2*q-x) q m (2*m-height q x m) := by
  have e := height_bound hq h m
  have f := height_mono hq (by omega : 1*q ≤ x) m
  rw [height_const hq,one_mul] at f
  have g := height_range hq x m
  refine ⟨f,e,?_⟩
  unfold AtFloor
  rw [Nat.mul_sub,Nat.sub_mul,mul_left_comm q 2 m,mul_assoc 2 q m]
  omega

end FracDenom.Rounded
