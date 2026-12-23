/-
Reduction of the numerator leaves only a few possibilities for the shortest directions.
-/
import FracDenom.StepCountCuts

open Finset
namespace FracDenom.StepCount
open Rings
variable {d a t s b t' r u i k m n j c l B x y : ℕ} {E : Finset ℕ}


theorem Direction.factor (h : Direction d a r j c) (v : Slope d a) (hn : n ∣ d) :
    n ∣ r ↔ n ∣ j := by
  have ht : n ∣ c*d := dvd_mul_of_dvd_right hn _
  refine ⟨fun he => (Nat.dvd_add_right ht).mp (h.eq ▸ dvd_mul_of_dvd_right he a),?_⟩
  intro he
  exact (v.red.symm.of_dvd_left hn).dvd_of_dvd_mul_left
    (show n ∣ a*r by rw [h.eq]; exact Nat.dvd_add ht he)

theorem Direction.two (h : Direction d a 2 2 c) (v : Slope d a) (hd : d%4 = 2) : False := by
  have hc : c = 1 := by have := h.up; have := h.under; omega
  have he := h.eq
  rw [hc,one_mul] at he
  have hm : 2 ∣ d := by omega
  have ha : 2 ∣ a := by omega
  have := Nat.dvd_gcd ha hm
  rw [v.red.gcd_eq_one] at this
  omega

def Few (B r j : ℕ) :=
  (r = B ∧ j = 1 ∧ (B = 2 ∨ B = 3 ∨ B = 5 ∨ B = 7)) ∨
  (B = 4 ∧ r = 2 ∧ j = 2) ∨ (B = 8 ∧ (r = 2 ∧ j = 4 ∨ r = 4 ∧ j = 2))

set_option synthInstance.maxSize 4096 in
theorem possibilities (B r j : ℕ) (hb : B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 ∨ B = 7 ∨ B = 8)
    (hr : 2 ≤ r) (hj : 0 < j) (hl : r*j ≤ B)
    (h₂ : 3 ≤ B → (2 ∣ r ↔ 2 ∣ j)) (h₃ : 4 ≤ B → (3 ∣ r ↔ 3 ∣ j))
    (h₄ : 5 ≤ B → r = 2 → j = 2 → False)
    (h₅ : 7 ≤ B → (5 ∣ r ↔ 5 ∣ j)) (h₇ : 8 ≤ B → (7 ∣ r ↔ 7 ∣ j)) :
    Few B r j := by
  have hu : B < 9 := by rcases hb with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have hv : r < 9 := (Nat.le_mul_of_pos_right _ hj).trans_lt (hl.trans_lt hu)
  have hw : j < 9 := (Nat.le_mul_of_pos_left _ (Nat.lt_of_lt_of_le (by decide : 0 < 2) hr)).trans_lt
    (hl.trans_lt hu)
  have check : ∀ (x y z : Fin 9), let B := x.val; let r := y.val; let j := z.val
      (B = 2 ∨ B = 3 ∨ B = 4 ∨ B = 5 ∨ B = 7 ∨ B = 8) →
      2 ≤ r → 0 < j → r*j ≤ B → (3 ≤ B → (2 ∣ r ↔ 2 ∣ j)) →
      (4 ≤ B → (3 ∣ r ↔ 3 ∣ j)) → (5 ≤ B → r = 2 → j = 2 → False) →
      (7 ≤ B → (5 ∣ r ↔ 5 ∣ j)) → (8 ≤ B → (7 ∣ r ↔ 7 ∣ j)) → Few B r j := by
    dsimp only [Few]
    decide +kernel
  exact check ⟨B,hu⟩ ⟨r,hv⟩ ⟨j,hw⟩ hb hr hj hl h₂ h₃ h₄ h₅ h₇

theorem feature (d : ℕ) (hd : d ≠ 90) :
    (3 ≤ level d → 2 ∣ d) ∧ (4 ≤ level d → 3 ∣ d) ∧ (5 ≤ level d → d%4=2) ∧
      (7 ≤ level d → 5 ∣ d) ∧ (8 ≤ level d → 7 ∣ d) := by
  unfold level
  split_ifs <;> norm_num <;> omega

theorem Direction.few (h : Direction d a r j c) (v : Slope d a) (hd : d ≠ 90)
    (hl : r*j ≤ level d) : Few (level d) r j := by
  obtain ⟨h₂,h₃,h₄,h₅,h₇⟩ := feature d hd
  have hh : 2 ≤ r := by have := h.up; have := h.under; omega
  refine possibilities _ _ _ ?_ hh h.drop hl (fun he => h.factor v (h₂ he))
    (fun he => h.factor v (h₃ he)) ?_ (fun he => h.factor v (h₅ he)) (fun he => h.factor v (h₇ he))
  · unfold level
    split_ifs <;> simp
  rintro he rfl rfl
  exact h.two v (h₄ he)

end FracDenom.StepCount
