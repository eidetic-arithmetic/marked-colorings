/-
Upward changes through the first level requiring descent.
-/
import FracDenom.WholeStahl
import FracDenom.LevelsPath
import FracDenom.LevelsTests

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

def Rise (h : ℕ → ℕ) := ∀ s, h s+2 ≤ h (s+1)

structure Band (c : ℕ) (f h : ℕ → ℕ) : Prop where
  base : Price f
  floor : Floor c f
  le : f ≤ h
  cap : ∀ s, f s < h s → h s ≤ c*s+(c-1)

theorem rising (hc : 3 ≤ c) (hf : Price f) (hl : Floor c f) : Rise f := by
  intro s
  apply Descent.next hf
  have w := Nat.mul_le_mul_right (s+1) hc
  exact le_trans (by omega) (hl (s+1))

variable (a : Band c f h)
include a

theorem Band.above : Floor c h := fun s => (a.floor s).trans (a.le s)

theorem Band.necessary (hh : Price h) (ht : Levels.Touch c f) : Levels.Touch c h := by
  obtain ⟨p,hp,he⟩ := ht
  obtain ⟨B,hB⟩ := small (series a.base) hp he.le
  apply touch_of_bound hh a.above (B := B+c)
  intro s
  rcases (a.le s).eq_or_lt with he|he
  · rw [← he]
    exact (hB s).trans (by omega)
  exact (a.cap s he).trans (by omega)

theorem Band.determined (hs : PriceSeries h) (ht : Levels.Touch c f → Levels.Touch c h) :
    ∃ B > 0, Determined h B := by
  by_cases he : Levels.Touch c f
  · exact from_touch hs a.above (ht he)
  obtain ⟨N,hN⟩ := beyond a.base a.floor he c
  refine finite_change a.base hs (B:=N) ?_
  intro i hi
  exact (a.le i).eq_or_lt.elim Eq.symm fun w =>
    (w.not_ge ((a.cap i w).trans ((Nat.add_le_add_left (Nat.sub_le c 1) _).trans (hN i hi)))).elim

theorem Band.touch_of_tail (e : ∀ i ≥ B, h i = f i) (ht : Levels.Touch c f) : Levels.Touch c h := by
  obtain ⟨p,hp,he⟩ := ht
  have hk := Nat.succ_pos B
  have hl : B ≤ (B+1)*p := le_trans (Nat.le_succ B) (Nat.le_mul_of_pos_right _ hp)
  refine ⟨(B+1)*p,Nat.mul_pos hk hp,?_⟩
  rw [e _ hl]
  refine le_antisymm ?_ (a.floor _)
  exact ((series a.base).mult_le _ p).trans_eq (by rw [he,mul_left_comm])

end FracDenom.Higher
