/-
Scale versus excess in a single observation. Rounding the fold
down to a whole number of copies costs only the excess over two.
-/
import FracDenom.DescentRule
import FracDenom.CompletionMargins

namespace FracDenom.Descent
open Rings

variable {s n p k B H t : ℕ}

def threshold (p k B H δ : ℕ) := H*(B*(δ+(p-2*k)*(k*H))+k)

theorem copies (h : Ratio p k) (hn : p*s ≤ k*n) (ht : 0 < t) :
    ∃ q e r, s = q*(k*t)+r ∧ n = q*(p*t)+e+2*r ∧
      r < k*t ∧ k*e = (k*n-p*s) + (p-2*k)*r := by
  let r := s % (k*t)
  let q := s / (k*t)
  have hr := Nat.mod_lt s (Nat.mul_pos h.den ht)
  have hs : s = q*(k*t)+r := by
    rw [mul_comm,add_comm]; exact (Nat.mod_add_div ..).symm
  let D := k*n-p*s
  have hu : k*n = p*s + D := (Nat.add_sub_of_le hn).symm
  have hd : p = 2*k+(p-2*k) := (Nat.add_sub_of_le h.room.le).symm
  have he : k*n = k*(q*(p*t)+2*r) + (D+(p-2*k)*r) := by
    calc
      _ = p*(q*(k*t)) + p*r + D := by rw [hu,hs,mul_add]
      _ = p*(q*(k*t)) + (2*k+(p-2*k))*r + D := by rw [← hd]
      _ = _ := by ring
  have hb : q*(p*t)+2*r ≤ n := Nat.le_of_mul_le_mul_left
    (le_trans (Nat.le_add_right ..) he.ge) h.den
  let e := n-(q*(p*t)+2*r)
  have hx : n = q*(p*t)+2*r+e := (Nat.add_sub_of_le hb).symm
  refine ⟨q,e,r,hs,by rwa [add_right_comm],hr,?_⟩
  have hl := congrArg (k*·) hx
  rw [Nat.mul_add,he] at hl
  exact (Nat.add_left_cancel hl).symm

theorem affordable (h : Ratio p k) (hn : p*s ≤ k*n)
    (hb : threshold p k B H (k*n-p*s) ≤ s) (ht : 0 < t) (hm : t ≤ H) :
    ∃ q e r, s = q*(k*t)+r ∧ n = q*(p*t)+e+2*r ∧ e*B < q := by
  obtain ⟨q,e,r,hs,he,hr,hd⟩ := copies h hn ht
  refine ⟨q,e,r,hs,he,?_⟩
  by_contra! hq
  have hl := hr.trans_le (Nat.mul_le_mul_left k hm)
  have hc : k*e ≤ (k*n-p*s)+(p-2*k)*(k*H) := by
    rw [hd]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hl.le) _
  apply hb.not_gt
  calc
    s = q*(k*t)+r := hs
    _ < e*B*(k*H)+k*H := Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul hq (Nat.mul_le_mul_left _ hm)) hl
    _ = H*(B*(k*e)+k) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _)

end FracDenom.Descent
