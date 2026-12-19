/-
The two rational bounds agree at three. In particular one
distinguished external edge detects exactly the same threshold.
-/
import FracDenom.LadderLower

open SimpleGraph
namespace FracDenom.Ladder
open Theta (Slots Assigned)

noncomputable def hi (D : ℕ) (c : ℝ) := (2*D+1)*c/(D*c+1)

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {t : Slots V}
    {D : ℕ} {c e : ℝ}

theorem upper (D : ℕ) (ht : Assigned G t) :
    fracChromaticNumber (net D G t) ≤ max (base D) (hi D (fracChromaticNumber G)) := by
  obtain ⟨s,hs,⟨n,h,he⟩,_⟩ := small_tight_fold G
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  rcases le_total n (3*s) with hn|hn
  · apply le_max_of_le_left
    apply ((lift_fold D ht (h.pad hn) le_rfl).ratio (by omega)).trans
    unfold base
    push_cast
    apply le_of_eq
    field_simp
    ring
  · apply le_max_of_le_right
    apply ((lift_fold D ht h hn).ratio (by omega)).trans
    have := Theta.nonneg G
    unfold hi
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity),he]
    exact le_of_eq (by ring)

theorem hi_le (D : ℕ) (hc : 0 ≤ c) : hi D c ≤ base D ↔ c ≤ 3 := by
  unfold hi base
  rw [div_le_iff₀ (by positivity),add_mul (2:ℝ) (1 / _),div_mul_eq_mul_div,← sub_le_iff_le_add',
    le_div_iff₀ (by positivity)]
  have hp : (0:ℝ) < 2*D+1 := by positivity
  rw [← mul_le_mul_iff_right₀ hp (b := c) (c := 3)]
  constructor <;> intro h <;> linarith

theorem lo_le (D : ℕ) (hc : 0 ≤ c) : lo D c ≤ base D ↔ c ≤ 3 := by
  unfold lo base
  rw [add_le_add_iff_left,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : (0:ℝ) < 2*D+1 := by positivity
  rw [← mul_le_mul_iff_right₀ h (b := c) (c := 3)]
  constructor <;> intro h' <;> linarith

variable [Nonempty V]

theorem threshold (hd : 0 < D) (ht : Assigned G t) :
    fracChromaticNumber (net D G t) = base D ↔ fracChromaticNumber G ≤ 3 := by
  have hh := Theta.nonneg G
  have hl := lower hd G t
  refine ⟨fun he => (lo_le D hh).mp ((le_max_right _ _).trans (hl.trans_eq he)),fun hg =>
    le_antisymm ((upper D ht).trans (max_le le_rfl ((hi_le D hh).mpr hg))) ((le_max_left _ _).trans hl)⟩

theorem excess (hd : 0 < D) (ht : Assigned G t) (he : 0 ≤ e) (hg : fracChromaticNumber G = 3+e) :
    (2*D+1)*e/((3*D+1)*(D*(9*D+4)*(3+e)+1)) ≤ fracChromaticNumber (net D G t)-base D ∧
    fracChromaticNumber (net D G t)-base D ≤ (2*D+1)*e/((3*D+1)*(3*D+1+D*e)) := by
  have a := (le_max_right _ _).trans (lower hd G t)
  have b := upper D ht
  rw [hg] at a b
  constructor
  · apply le_trans _ (sub_le_sub_right a (base D))
    unfold base lo
    apply le_of_eq
    field_simp
    ring
  · apply le_trans (sub_le_sub_right b (base D))
    rw [sub_le_iff_le_add]
    refine max_le (le_add_of_nonneg_left (by positivity)) ?_
    unfold base hi
    apply le_of_eq
    field_simp
    ring

theorem transfer (hd : 0 < D) (ht : Assigned G t) {R : ℝ}
    (hl : 0 < fracChromaticNumber G-3) (hu : fracChromaticNumber G-3 ≤ Real.exp (-R)) :
    0 < fracChromaticNumber (net D G t)-base D ∧
    (3*D+1)*(fracChromaticNumber (net D G t)-base D) ≤ Real.exp (-R) := by
  obtain ⟨a,b⟩ := excess hd ht hl.le (by ring)
  refine ⟨lt_of_lt_of_le (by positivity) a,?_⟩
  rw [mul_comm,← le_div_iff₀ (by positivity)]
  refine b.trans (le_trans ?_ (div_le_div_of_nonneg_right hu (by positivity)))
  rw [div_le_div_iff₀ (by positivity) (by positivity),← mul_assoc,
    mul_comm ((2:ℝ)*D+1) (fracChromaticNumber G-3),mul_right_comm]
  exact mul_le_mul_of_nonneg_left (by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) D) hl.le
    linarith [Nat.cast_nonneg (α := ℝ) D]) (by positivity)

end FracDenom.Ladder
