/-
Use a control of the largest affordable area, independent of
the required sample length and of the integer ratio.
-/
import FracDenom.DialsCode
import FracDenom.CircleCell

namespace FracDenom.Dials
open Branch Radix Base3

variable {m n v N C a g w t u : ℕ}

theorem height_fits (hp : 0 < N) (ha : 1 ≤ a) (hc : 4*C ≤ a^2)
    (hm : 0 < m) (hu : N < 4*C*(m*m)) :
    a^(Nat.log (a^4) N) ≤ m := by
  let g := Nat.log (a^4) N
  by_cases hg : g = 0
  · change a^g ≤ m
    rw [hg,pow_zero]; exact hm
  have hl : 4*C ≤ (a^g)^2 :=
    hc.trans (Nat.pow_le_pow_left (show a ≤ a^g from by
      simpa only [pow_one] using Nat.pow_le_pow_right ha (show 1 ≤ g by omega)) 2)
  have he : (a^g)^2*(a^g)^2 ≤ N := by
    rw [← pow_add,← pow_mul,mul_comm,pow_mul]
    exact Nat.pow_log_le_self (a^4) hp.ne'
  change a^g ≤ m
  have hh := (he.trans_lt hu).trans_le (Nat.mul_le_mul_right (m*m) hl)
  have := Nat.lt_of_mul_lt_mul_left hh
  nlinarith

theorem reserve {R : ℝ} (hR : 24 ≤ R) (hp : 1 ≤ C) (ha : 1 ≤ a) (hc : 4*C ≤ a^2)
    (hN : (↑(4*C:ℕ):ℝ)*(R) ≤ N) :
    ∃ h n, 2^h*2^h = n+1 ∧ 1 ≤ n ∧ R ≤ (↑(n+1:ℕ):ℝ) ∧
      C*(n+1) ≤ N ∧ a^(Nat.log (a^4) N) ≤ 2^h := by
  have hC : 4*C ≤ N := by
    exact_mod_cast (show (↑(4*C:ℕ):ℝ) ≤ N by
      apply le_trans _ hN
      exact le_mul_of_one_le_right (by positivity) (by linarith [hR]))
  let h := Nat.log 4 (N/C)
  have hl := Nat.pow_log_le_self 4 (Nat.ne_of_gt (Nat.div_pos (by omega : C ≤ N) hp))
  have ht : N/C < 4^(h+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hu : N < 4*C*4^h := by
    apply ((Nat.div_lt_iff_lt_mul hp).mp ht).trans_eq
    rw [pow_succ]; ring
  have hh : R ≤ (↑(4^h:ℕ):ℝ) := by
    have hu' : (N:ℝ) < (↑(4*C:ℕ):ℝ)*(↑(4^h:ℕ):ℝ) := by exact_mod_cast hu
    exact (lt_of_mul_lt_mul_left (hN.trans_lt hu') (by positivity)).le
  have hn : 24 ≤ 4^h := by
    exact_mod_cast (show (24:ℝ) ≤ (↑(4^h:ℕ):ℝ) by linarith [hR])
  have he : 4^h-1+1 = 4^h := by omega
  have hx : 2^h*2^h = 4^h := by rw [← mul_pow]; rfl
  refine ⟨h,4^h-1,hx.trans he.symm,by omega,by rw [he]; exact hh,?_,?_⟩
  · rw [he,mul_comm]; exact (Nat.le_div_iff_mul_le hp).mp hl
  · exact height_fits (by omega) ha hc (by positivity) (by rw [hx]; exact hu)

theorem select (hp : 1 ≤ C) (ha : 1 ≤ a) (hc : 4*C ≤ a^2)
    (hN : (↑(4*C:ℕ):ℝ)*(24*forcingSize v) ≤ N) :
    ∃ h n, 2^h*2^h = n+1 ∧ 1 ≤ n ∧ 24*forcingSize v ≤ (↑(n+1:ℕ):ℝ) ∧
      C*(n+1) ≤ N ∧ a^(Nat.log (a^4) N) ≤ 2^h :=
  reserve (by linarith [forcingSize_ge_one v]) hp ha hc hN

theorem charge (h : m*m = n+1) (hg : (cap 8+1)^g ≤ m)
    (hw : w ≤ 33*m) (ht : t ≤ 18000*(n+1)) (hu : u ≤ cost m n) :
    Guard.fee 6 g w (4*m+2) (2*(n+1)) t u ≤ 100000000*(n+1) ∧
    price 8 g (2*(2+(w+3))+3) (4*t+123) ≤ 100000000*(n+1) := by
  have he : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m he
  have ha : (2*(w+(4*m+2)+3)+3)*(cap 8+1)^g ≤ 87*(n+1) := by
    apply le_trans (Nat.mul_le_mul_left _ hg)
    nlinarith only [h,hm,Nat.mul_le_mul_right m hw]
  have hb : (2*(2+(w+3))+3)*(cap 8+1)^g ≤ 79*(n+1) := by
    apply le_trans (Nat.mul_le_mul_left _ hg)
    nlinarith only [h,hm,Nat.mul_le_mul_right m hw]
  have hc := cost_le h
  unfold Guard.fee price Guard.work
  rw [show (6:ℕ)+2 = 8 by decide]
  omega

end FracDenom.Dials
