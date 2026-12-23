/-
Repeated descent gives the upper bound. The product rule reads all lower budgets through c minus two.
-/
import FracDenom.WholeTight

open Finset SimpleGraph
namespace FracDenom.Whole


open IntegerLine Palettes
variable {c s t n b q r : ℕ} {V : Type} {G : SimpleGraph V}
variable {H : Finset (ℕ × ℕ)} [Nonempty H]

theorem repeat_descent (hc : 3 ≤ c) (d : ℕ) (h : HasFold G (t+r) (c*(t+r)+d)) :
    HasFold G t (c*t+((c-2)*r+d)) := by
  induction r generalizing t with
  | zero => simpa using h
  | succ r ih =>
    have z := ih (t:=t+1) (by rw [show t+1+r=t+(r+1) by omega]; exact h)
    apply Descent.lower
    · exact le_trans (Nat.le_mul_of_pos_left _ (by omega : 0<c)) (Nat.le_add_right ..)
    rw [mul_add,mul_one] at z
    rw [mul_add,mul_one]
    convert z using 1
    omega

theorem upper (hs : 0 < s) (hc : 3 ≤ c) (b : ℕ) (e : t+r=s*q) :
    foldPrice (Farey.kg (c*s+b) s hs) t ≤ c*t+((c-2)*r+b*q) := by
  apply HasFold.bound
  apply repeat_descent hc
  rw [e,← mul_assoc,← add_mul,mul_comm s,mul_comm _ q]
  exact (Median.kg_names _ hs).mul q

theorem floor (hs : 0 < s) (c : ℕ) (b : ℕ) (t : ℕ) :
    c*t ≤ foldPrice (Farey.kg (c*s+b) s hs) t := by
  obtain ⟨V,i,G,he⟩ := Swing.Price.linear c
  have g : HasFold G s (c*s+b) := foldPrice.le.mp (by rw [he]; exact Nat.le_add_right ..)
  have l := (Levels.pull (foldPrice.has (Farey.kg (c*s+b) s hs) t) g).bound
  rwa [he] at l

theorem read_price (hs : 0 < s) (hc : 3 ≤ c) (hb : b ≤ c-2) (d : ℕ) :
    HasFold (Farey.kg (c*s+d) s hs) t (c*t+b) ↔
      (∃ k, s*k=t ∧ d*k ≤ b) ∨ (b=c-2 ∧ d=0 ∧ s ∣ t+1) := by
  rcases hb.eq_or_lt with rfl|h
  · rw [single hs hc (Nat.le_add_right ..)]
    simp
  rw [Levels.single hs (show b+2<c by omega) (Nat.le_add_right ..)]
  simp [h.ne]

end FracDenom.Whole
