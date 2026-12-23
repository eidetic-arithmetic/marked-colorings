/-
The system of boxes and the control need different areas.
A single large control absorbs every common bit.
-/
import FracDenom.TrayBudget

namespace FracDenom.Tray
open Branch Base3 Radix

variable {k j n m r h N M L g u : ℕ}

def girth (N : ℕ) := Nat.log (90902^4) N

noncomputable def budgetN (k j M L : ℕ) : ℝ :=
  576000000000*((↑(k*j+j*j:ℕ):ℝ)*forcingSize M + forcingSize L)

theorem degree : cap 10+2 = 90903 := by decide

theorem select_areas (hL : 0 < L) (hN : budgetN k j M L ≤ N) :
    ∃ h r p n, h*h = r+1 ∧ 24*forcingSize M ≤ (↑(r+1:ℕ):ℝ) ∧
      2^p*2^p = n+1 ∧ 1 ≤ n ∧ (k*j+j*j)*(r+1) ≤ n+1 ∧
      L ≤ scale n ∧ 1500000000*(n+1) ≤ N ∧ (cap 10+1)^girth N ≤ 2^p := by
  obtain ⟨h,r,ha,hl,hu⟩ := area M
  let z := k*j+j*j
  let R := (↑(z*(r+1):ℕ):ℝ) + 24*forcingSize L
  have ht : 24*forcingSize L ≤ R := le_add_of_nonneg_left (by positivity)
  have hr : 24 ≤ R := le_trans (by linarith [forcingSize_ge_one L]) ht
  have hb : (↑(4*1500000000:ℕ):ℝ)*R ≤ (N:ℝ) := by
    change 576000000000*((z:ℝ)*forcingSize M + forcingSize L) ≤ (N:ℝ) at hN
    have he := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) z)
    dsimp [R]
    push_cast at he ⊢
    linarith [forcingSize_ge_one L]
  obtain ⟨p,n,hp,hn,hc,ho,hg⟩ := Dials.reserve (a := 90902) (C := 1500000000)
    hr (by decide) (by decide) (by decide) hb
  have hw : (↑(z*(r+1):ℕ):ℝ) ≤ R :=
    le_add_of_nonneg_right (mul_nonneg (by norm_num) (by linarith [forcingSize_ge_one L]))
  have hq := (Dials.encode le_rfl hL hp (ht.trans hc)).1
  refine ⟨h,r,p,n,ha,hl,hp,hn,?_,hq.le.trans (at_least _),ho,?_⟩
  · exact_mod_cast hw.trans hc
  · rw [show cap 10+1 = 90902 by decide]
    exact hg

end FracDenom.Tray
