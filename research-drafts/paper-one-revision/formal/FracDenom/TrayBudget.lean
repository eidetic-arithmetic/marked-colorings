/-
The control uses area R. Each coordinate needs a pool of at
most 67 times the square root of the target area. The labels
reuse these pools, so the total number of labels enters linearly.
-/
import FracDenom.TrayPlan
import FracDenom.DialsBudget

namespace FracDenom.Tray
open Branch Base3 Radix

variable {k j n m r h N M L g u : ℕ}

theorem area (M : ℕ) : ∃ h n, h*h = n+1 ∧ 24*forcingSize M ≤ (↑(n+1:ℕ):ℝ) ∧
    (↑(n+1:ℕ):ℝ) ≤ 96*forcingSize M := by
  have hex : ∃ p : ℕ, 24*forcingSize M ≤ (4:ℝ)^p :=
    (pow_unbounded_of_one_lt (24*forcingSize M) (by norm_num : (1:ℝ) < 4)).imp fun _ e => e.le
  let p := Nat.find hex
  have hl : 24*forcingSize M ≤ (4:ℝ)^p := Nat.find_spec hex
  have hp : 1 ≤ p := Nat.pos_of_ne_zero fun e => by
    rw [e,pow_zero] at hl
    linarith [forcingSize_ge_one M]
  have hh : (4:ℝ)^(p-1) < 24*forcingSize M :=
    lt_of_not_ge (Nat.find_min hex (show p-1 < Nat.find hex by change p-1 < p; omega))
  have hu : (4:ℝ)^p ≤ 96*forcingSize M := by
    have he : (4:ℝ)^p = 4^(p-1)*4 := by rw [← pow_succ,Nat.sub_add_cancel hp]
    linarith
  have h₁ : 0 < 4^p := by positivity
  refine ⟨2^p,4^p-1,?_,?_,?_⟩
  · rw [← mul_pow,Nat.sub_add_cancel h₁]; rfl
  · rw [Nat.sub_add_cancel h₁]; exact_mod_cast hl
  · rw [Nat.sub_add_cancel h₁]; exact_mod_cast hu

theorem pools (he : m*m = n+1) (ha : h*h = r+1) (hj : 0 < j)
    (hb : (k*j+j*j)*(r+1) ≤ n+1) :
    k ≤ n+1 ∧ k*j*(r+1) ≤ n+1 ∧ j*h ≤ m ∧ j ≤ m := by
  rw [add_mul] at hb
  have ht : k*j*(r+1) ≤ n+1 := by omega
  have hx : j*h ≤ m := by
    have hl : j*h*(j*h) ≤ m*m := by
      rw [he,show j*h*(j*h) = j*j*(h*h) by ring,ha]; omega
    nlinarith
  have hh : 0 < h := Nat.pos_of_ne_zero fun e => by simp [e] at ha
  exact ⟨((Nat.le_mul_of_pos_right k hj).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))).trans ht,
    ht,hx,(Nat.le_mul_of_pos_right j hh).trans hx⟩

theorem charges (he : m*m = n+1) (ha : h*h = r+1) (hj : 0 < j)
    (hb : (k*j+j*j)*(r+1) ≤ n+1) (hg : (cap 10+1)^g ≤ m) (hu : u ≤ cost m n) :
    Guard.fee 8 g (2*m+j*(67*h+1)) (4*m+2) (2*(n+1))
      (Plan.cost m k j (38000*(r+1))) u ≤ 1500000000*(n+1) := by
  obtain ⟨hk,hc,hl,hd⟩ := pools he ha hj hb
  have hp : 1 ≤ m := Nat.pos_of_ne_zero fun e => by simp [e] at he
  have hm : m ≤ m*m := Nat.le_mul_of_pos_left m hp
  have ht : Plan.cost m k j (38000*(r+1)) ≤ 266080*(n+1) := by
    unfold Plan.cost addressCost oneCost sumCost
    rw [show budget 2 = 25 by decide]
    nlinarith only [hm,he,hk,hc,Nat.zero_le n]
  have hw : 2*(2*m+j*(67*h+1)+(4*m+2)+3)+3 ≤ 161*m := by
    nlinarith only [hl,hd,hp]
  have hs : (2*(2*m+j*(67*h+1)+(4*m+2)+3)+3)*(cap 10+1)^g ≤ 161*(n+1) :=
    (Nat.mul_le_mul hw hg).trans_eq (by rw [mul_assoc,he])
  have ht' := cost_le he
  unfold Guard.fee price Guard.work
  rw [show (8:ℕ)+2 = 10 by decide]
  omega

end FracDenom.Tray
