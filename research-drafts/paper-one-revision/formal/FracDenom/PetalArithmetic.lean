/-
Read the two averaging steps backwards at equality. The old
output is recovered in the integers without division.
-/
import FracDenom.PetalHalf

namespace FracDenom.Petal

variable {B c m x y z : ℕ}

theorem range (hb : 0 < B) (hc : c ≤ B)
    (hm : m ≤ x) (he : c*x+B*m = B*z+c*m) : m ≤ z ∧ z ≤ x := by
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hb
    linarith only [he,Nat.mul_le_mul_left c hm]
  apply Nat.le_of_mul_le_mul_left _ hb
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hc
  linarith only [he,Nat.mul_le_mul_left a hm]

theorem skip_forward (h : c*x+B*m ≤ B*y+c*m) (e : y+m ≤ 2*z) :
    c*x+(2*B)*m ≤ (2*B)*z+c*m := by
  linarith only [h,Nat.mul_le_mul_left B e]

theorem use_forward (h : c*x+B*m ≤ B*y+c*m) (e : x+y ≤ 2*z) :
    (B+c)*x+(2*B)*m ≤ (2*B)*z+(B+c)*m := by
  linarith only [h,Nat.mul_le_mul_left B e]

theorem skip_backward (hb : 0 < B) (hc : c ≤ B)
    (hm : m ≤ x) (he : c*x+(2*B)*m = (2*B)*z+c*m) :
    ∃ y, m ≤ y ∧ y ≤ x ∧ c*x+B*m = B*y+c*m ∧ y+m = 2*z := by
  have g := range (show 0 < 2*B by omega) (show c ≤ 2*B by omega) hm he
  let y := 2*z-m
  have ey : y+m = 2*z := by unfold y; omega
  have e : c*x+B*m = B*y+c*m := by linarith only [he,congrArg (B*·) ey]
  obtain ⟨l,u⟩ := range hb hc hm e
  exact ⟨_,l,u,e,ey⟩

theorem use_backward (hb : 0 < B) (hc : c ≤ B)
    (hm : m ≤ x ∧ x ≤ 2*m) (he : (B+c)*x+(2*B)*m = (2*B)*z+(B+c)*m) :
    ∃ y, m ≤ y ∧ y ≤ x ∧ c*x+B*m = B*y+c*m ∧
      m ≤ z ∧ z ≤ 2*m ∧ z ≤ x ∧ x ≤ z+m ∧ x+y = 2*z := by
  have g := range (show 0 < 2*B by omega) (show B+c ≤ 2*B by omega) hm.1 he
  let y := 2*z-x
  have ey : x+y = 2*z := by unfold y; omega
  have e : c*x+B*m = B*y+c*m := by linarith only [he,congrArg (B*·) ey]
  obtain ⟨l,u⟩ := range hb hc hm.1 e
  exact ⟨_,l,u,e,by omega⟩

end FracDenom.Petal
