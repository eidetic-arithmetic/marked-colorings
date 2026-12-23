/-
A single-step correction for an arbitrary subadditive edit.
-/
import FracDenom.HigherCover

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

def repair (h : ℕ → ℕ) : ℕ → ℕ
  | 0 => h 0
  | s+1 => max (h (s+1)) (h s+2)

theorem at_least (h : ℕ → ℕ) : h ≤ repair h := by
  intro s
  cases s with
  | zero => exact le_rfl
  | succ s => exact le_max_left ..

theorem least (y : h ≤ u) (r : Rise u) : repair h ≤ u := by
  intro s
  cases s with
  | zero => exact y _
  | succ s => exact max_le (y _) ((Nat.add_le_add_right (y s) 2).trans (r s))

theorem repair_series (y : PriceSeries h) : PriceSeries (repair h) := by
  have z : repair h 0 = 0 := y.zero
  refine ⟨z,fun i j => ?_⟩
  rcases i with _|i
  · simp [z]
  have e := at_least h j
  have h₁ := (y.add (i+1) j).trans (Nat.add_le_add (at_least h _) e)
  have h₂ := y.add i j
  rw [Nat.succ_add,repair] at h₁ ⊢
  rw [repair]
  refine max_le h₁ ?_
  calc
    h (i+j)+2 ≤ h i+h j+2 := Nat.add_le_add_right h₂ _
    _ = h i+2+h j := add_right_comm ..
    _ ≤ _ := Nat.add_le_add (le_max_right ..) e

variable (a : Band c f h)
include a

theorem Band.forced (hc : 3 ≤ c) (e : h (s+1) < h s+2) :
    h s=c*s+(c-1) ∧ h (s+1)=c*(s+1) ∧ repair h (s+1)=c*(s+1)+1 := by
  have z := a.above (s+1)
  have d : f s < h s := lt_of_not_ge fun n => e.not_ge
    ((Nat.add_le_add_right n _).trans ((rising hc a.base a.floor s).trans (a.le _)))
  have := a.cap s d
  rw [repair,mul_add,mul_one] at *
  omega

theorem Band.corrected (hc : 3 ≤ c) : Band c f (repair h) := by
  refine ⟨a.base,a.floor,a.le.trans (at_least h),?_⟩
  intro s e
  rcases s with _|s
  · exact a.cap 0 e
  rcases le_or_gt (h s+2) (h (s+1)) with l|l
  · rw [repair,max_eq_left l] at e ⊢
    exact a.cap _ e
  rw [(a.forced hc l).2.2]
  omega

theorem Band.repaired_rise (hc : 3 ≤ c) : Rise (repair h) := by
  intro s
  have x : h s+2 ≤ repair h (s+1) := le_max_right ..
  rcases s with _|s
  · exact x
  rcases le_or_gt (h s+2) (h (s+1)) with l|l
  · rw [show repair h (s+1) = h (s+1) by rw [repair,max_eq_left l]]
    exact x
  have z := (a.corrected hc).above (s+1+1)
  rw [(a.forced hc l).2.2]
  rw [mul_add c (s+1),mul_one] at z
  omega

theorem Band.after (he : ∀ i ≥ B, h i = f i) (hc : 3 ≤ c) (i : ℕ) (l : B+1 ≤ i) :
    repair h i = f i := by
  rcases i with _|s
  · omega
  rw [repair,he _ (by omega),he _ (by omega),max_eq_left (rising hc a.base a.floor _)]

theorem Band.finite_repair (he : ∀ i ≥ B, h i = f i) (hc : 3 ≤ c) (hs : PriceSeries h) :
    Price (repair h) :=
  ((a.corrected hc).finite hc (a.after he hc)).mpr ⟨repair_series hs,a.repaired_rise hc⟩

end FracDenom.Higher
