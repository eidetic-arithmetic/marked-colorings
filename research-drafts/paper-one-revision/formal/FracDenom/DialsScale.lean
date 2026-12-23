/-
Use r+1 digits. Only the first r prefixes go into the Walsh
arrays. The last two digits can then use an independent sample.
-/
import FracDenom.RadixPositive
import FracDenom.PrefixArithmetic

open Finset
namespace FracDenom.Dials
open Radix FracDenom.Count

variable {A : Type} {n s t c : ℕ}

def index (n c j : ℕ) : Place n := ⟨digit (n+1) c (n+2) j,digit_lt (by omega)⟩

def amount (n c t j : ℕ) := digitPrefix (n+1) c (n+2) j * t

def left (n c t : ℕ) (i : Place n) := amount n c t i.val
def line (n t : ℕ) (i : Place n) := i.val*t

theorem start (hc : c < (n+1)^(n+2)) (t) : left n c t 0 = 0 := by
  rw [left,Fin.val_zero,amount,prefix_zero hc,zero_mul]

theorem last (n c t) : amount n c t (n+2) = c*t := by rw [amount,prefix_last]

theorem step (c t) {j : ℕ} (hj : j < n+2) :
    amount n c t (j+1) = (n+1)*amount n c t j + line n t (index n c j) := by
  unfold amount line index
  rw [prefix_step hj,add_mul,mul_assoc]

theorem grows (c t) {j : ℕ} (hj : j < n+2) :
    (n+1)*amount n c t j ≤ amount n c t (j+1) := (step c t hj).symm ▸ Nat.le_add_right ..

theorem earlier (hn : 1 ≤ n) (c t) :
    ∑ i : Fin n, left n c t i.castSucc ≤ left n c t (Fin.last n) := by
  have he (k) (hk : k ≤ n) : ∑ i ∈ range k, amount n c t i ≤ amount n c t k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have hh := grows c t (show k < n+2 by omega)
      have hl := Nat.mul_le_mul_right (amount n c t k) (show 2 ≤ n+1 by omega)
      have := ih (by omega)
      omega
  simp only [left,Fin.val_castSucc,Fin.val_last]
  rw [Fin.sum_univ_eq_sum_range (amount n c t)]
  exact he n le_rfl

theorem first_room (hn : 3 ≤ n) (hc : c*t ≤ s) :
    2*(n+1+1)*(∑ i, left n c t i) ≤ s := by
  have hp := prefix_sum_bound (r := n+1) (k := c) (l := n+2) (by omega) (by omega)
  have ha : 2*(n+1+1) ≤ (n+1)*((n+1)-1) := by
    rw [Nat.add_sub_cancel]
    nlinarith
  have hl : (∑ i, left n c t i) = (∑ j ∈ range (n+2-1), digitPrefix (n+1) c (n+2) j)*t := by
    simp only [left,amount,Finset.sum_mul,show n+2-1 = n+1 by omega]
    rw [Fin.sum_univ_eq_sum_range (fun j => digitPrefix (n+1) c (n+2) j*t)]
  rw [hl,← mul_assoc]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ha).trans hp)).trans hc

theorem digit_room (hn : 1 ≤ n) (hs : (n+1)^2*t ≤ s) :
    2*((∑ i, line n t i)+t) ≤ s := by
  have he (k) : 2 * (∑ j ∈ range k, j) + k = k^2 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      nlinarith
  have hb : 2*((∑ j ∈ range (n+1), j)+1) ≤ (n+1)^2 := by have := he (n+1); omega
  have hi := (Nat.mul_le_mul_right t hb).trans hs
  simp only [line]
  rw [Fin.sum_univ_eq_sum_range (fun j => j*t),← Finset.sum_mul]
  rwa [mul_assoc 2,add_mul,one_mul] at hi

end FracDenom.Dials
