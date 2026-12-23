/-
Use a square power of two, so there is one bit for each half of
an address. Its area is at most 24 times the inverse cost scale.
-/
import FracDenom.DialsRatio
import FracDenom.ForcingScale
import FracDenom.GuardOrder

namespace FracDenom.Dials
open Branch Radix Base3

variable {A : Type} {m n h v : ℕ}

theorem letters_card [Fintype A] : Fintype.card (Letters A) = 16*Fintype.card A+17 := by
  simp only [Letters,Pair,Pad,Input,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_bool,Fintype.card_fin]
  omega

theorem ratio_le (he : m*m = n+1) : ratioCost m n ≤ 18000*(n+1) := by
  have hp : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at he
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m hp
  unfold ratioCost mulCost firstCost loadCost Grid.halfCost oneCost
  rw [show budget 6 = 385 by decide]
  nlinarith only [hm,he,Nat.zero_le n]

theorem power_mono {a b : ℕ} (h : a ≤ b) (hp : 1 ≤ b) : a^a ≤ b^b :=
  (Nat.pow_le_pow_left h a).trans (Nat.pow_le_pow_right hp h)

def fits (v h : ℕ) := v < (4^h)^(4^h)

instance (v h : ℕ) : Decidable (fits v h) := by unfold fits; infer_instance

theorem round_up (hv : 16 ≤ v) : ∃ k, fits v k ∧ (↑(4^k:ℕ):ℝ) ≤ 24*forcingSize v := by
  obtain ⟨j,-,-,hj,hc⟩ := exists_radix v (by omega)
  let k := (j+1)/2
  have he : 4^k = 2^(2*k) := (pow_mul 2 2 k).symm
  have h₁ : 2^j ≤ 4^k := he.symm ▸ Nat.pow_le_pow_right (by decide : 0 < 2)
      (show j ≤ 2*k from by unfold k; omega)
  have h₂ : 4^k ≤ 2*2^j := by
    rw [he,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  refine ⟨k,hj.trans_le (power_mono h₁ (show 0 < 4^k by positivity)),?_⟩
  have : (↑(4^k:ℕ):ℝ) ≤ 2*(↑(2^j:ℕ):ℝ) := by exact_mod_cast h₂
  linarith

theorem choose (hv : 16 ≤ v) :
    ∃ h n, 2^h * 2^h = n+1 ∧ 3 ≤ n ∧ (n+1)^2 ≤ v ∧ v < (n+1)^(n+1) ∧
      (↑(n+1:ℕ):ℝ) ≤ 24*forcingSize v := by
  obtain ⟨k,hk,hc⟩ := round_up hv
  have hex : ∃ h, fits v h := ⟨k,hk⟩
  let h := Nat.find hex
  have hh : fits v h := Nat.find_spec hex
  have hm : h ≤ k := Nat.find_min' hex hk
  have ho : 1 ≤ h := Nat.pos_of_ne_zero fun e => by simp [fits,e] at hh; omega
  have hp : 4 ≤ 4^h := Nat.pow_le_pow_right (by decide : 0 < 4) ho
  have he : 4^h - 1 + 1 = 4^h := by omega
  have hd : (4^h)^2 ≤ v := by
    by_cases h₁ : h = 1
    · rw [h₁]; exact hv
    let a := 4^(h-1)
    have ha : 4 ≤ a := Nat.pow_le_pow_right (by decide : 0 < 4) (by omega : 1 ≤ h-1)
    have hprev : a^a ≤ v := Nat.le_of_not_gt (Nat.find_min hex
      (show h-1 < Nat.find hex by change h-1 < h; omega))
    apply le_trans _ ((Nat.pow_le_pow_right (by omega : 0 < a) ha).trans hprev)
    have hr : 4^h = a*4 := by unfold a; rw [← pow_succ,Nat.sub_add_cancel ho]
    rw [hr,mul_pow,show a^4 = a^2*a^2 by ring]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha 2)
  refine ⟨h,4^h-1,?_,by omega,by rwa [he],by rw [he]; exact hh,?_⟩
  · rw [← mul_pow,he]; rfl
  · rw [he]
    have ht : 4^h ≤ 4^k := Nat.pow_le_pow_right (by decide) hm
    exact (show (↑(4^h:ℕ):ℝ) ≤ (↑(4^k:ℕ):ℝ) by exact_mod_cast ht).trans hc

end FracDenom.Dials
