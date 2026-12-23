/-
Growing girth at bounded degree. The same graph order and horizon
work for every prescribed mass up to the horizon.
-/
import FracDenom.GirthRise

open Filter Real
namespace FracDenom.Girth
open Rings

variable {p k N : ℕ} {ε : ℝ}

noncomputable def height (p : ℕ) (ε : ℝ) (N : ℕ) :=
  ⌊(1-ε)*log (log N) / log (allowance p+1:ℝ)⌋₊

theorem allowance_pos (hp : 0 < p) : 0 < allowance p := by
  have h := cap_pos (width_pos p)
  unfold allowance limit
  positivity

theorem increasing (hp : 0 < p) (hε : ε < 1) :
    Tendsto (height p ε) atTop atTop := by
  have h : Tendsto (fun N : ℕ => log (log N)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_nat_floor_atTop.comp
  have ha : (1:ℝ) < allowance p + 1 :=
    lt_add_of_pos_left _ (by exact_mod_cast allowance_pos hp)
  exact (h.const_mul_atTop (sub_pos.mpr hε)).atTop_div_const (log_pos ha)

theorem height_bound (hp : 0 < p) (hε : ε ≤ 1) (hn : 1 ≤ log N) :
    (layers p (height p ε N):ℝ) ≤ 8*width p*(log N)^(1-ε) := by
  have ha := log_pos (show (1:ℝ) < allowance p + 1 from
    lt_add_of_pos_left _ (by exact_mod_cast allowance_pos hp))
  have hb : (height p ε N:ℝ)*log (allowance p+1:ℝ) ≤ (1-ε)*log (log N) :=
    (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg
      (mul_nonneg (sub_nonneg.mpr hε) (log_nonneg hn)) ha.le))
  have he : (allowance p+1:ℝ)^height p ε N ≤ (log N)^(1-ε) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_pow,
      rpow_def_of_pos (by linarith : 0 < log N),log_exp,mul_comm (log (log N))]
    exact hb
  have hf : layers p (height p ε N) =
      8*width p*((allowance p+1)^height p ε N) := by simp [layers,copies,allowance]
  rw [hf]
  push_cast
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem eventually_log_square (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, c*(log N)^2 ≤ N := by
  have h := ((isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1 by norm_num)).const_mul_left c).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h] with N hN
  simp only [Real.rpow_two,Real.rpow_one,Real.norm_eq_abs,one_mul,abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N)] at hN
  exact (le_abs_self _).trans hN

theorem size_threshold (h : Ratio p k) (h₀ : 0 ≤ ε) (h₁ : ε ≤ 1) :
    ∀ᶠ N : ℕ in atTop, 2*(p*layers p (height p ε N))*layers p (height p ε N) ≤ N ∧
      2*threshold p k*layers p (height p ε N) ≤ N := by
  have hp := h.den.trans h.lt
  have hh : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hh.eventually (eventually_ge_atTop 1),
    eventually_log_square (2*p*(8*(width p:ℝ))^2),
    eventually_log_square (2*threshold p k*(8*(width p:ℝ)))] with N hn hN ht
  have ha : (layers p (height p ε N):ℝ) ≤ 8*width p*log N :=
    (height_bound hp h₁ hn).trans (mul_le_mul_of_nonneg_left
      (by simpa using rpow_le_rpow_of_exponent_le hn (sub_le_self 1 h₀)) (by positivity))
  constructor
  · have h' : (2:ℝ)*(p*layers p (height p ε N))*layers p (height p ε N) ≤ N := by
      calc
        _ ≤ 2*(p*(8*width p*log N))*(8*width p*log N) := by gcongr
        _ = 2*p*(8*(width p:ℝ))^2*(log N)^2 := by ring
        _ ≤ _ := hN
    exact_mod_cast h'
  · have h' : (2:ℝ)*threshold p k*layers p (height p ε N) ≤ N := by
      have hlog : log N ≤ (log N)^2 := by nlinarith
      calc
        _ ≤ 2*threshold p k*(8*(width p:ℝ)*log N) := by gcongr
        _ = 2*threshold p k*(8*(width p:ℝ))*log N := by ring
        _ ≤ 2*threshold p k*(8*(width p:ℝ))*(log N)^2 := by gcongr
        _ ≤ _ := ht
    exact_mod_cast h'

theorem growing (h : Ratio p k) (h₀ : 0 < ε) (h₁ : ε < 1) :
    Tendsto (height p ε) atTop atTop ∧
    ∀ᶠ N : ℕ in atTop, ∃ L : ℕ, 1 ≤ L ∧
      (N:ℝ)*(log N)^ε / (3840000000000*(p:ℝ)*k*width p) ≤ log L ∧
      RiseFamily p k (height p ε N) L N := by
  have hp := h.den.trans h.lt
  have hk := h.den
  have hw := width_pos p
  have hh : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨increasing hp h₁,?_⟩
  filter_upwards [hh.eventually (eventually_ge_atTop 1),size_threshold h h₀.le h₁.le] with N hn ht
  obtain ⟨L,hl,he,hf⟩ := high_girth h ht.1 ht.2
  have hy := layers_pos p (height p ε N)
  have hx : 0 < log N := lt_of_lt_of_le zero_lt_one hn
  refine ⟨L,hl,le_trans ?_ he,hf⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ N*(log N)^ε*(480000000000*p*k*(8*width p*(log N)^(1-ε))) := by
      gcongr
      exact height_bound hp h₁.le hn
    _ = N*((log N)^ε*(log N)^(1-ε))*(3840000000000*p*k*width p) := by ring
    _ = _ := by rw [← rpow_add hx,add_sub_cancel,Real.rpow_one]

end FracDenom.Girth
