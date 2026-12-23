/-
A nonzero turn in the allotted time is necessarily negative.
All steps attain equality, so the short traces are counted exactly.
-/
import FracDenom.ClockSum

open Finset SimpleGraph
namespace FracDenom.OddPal

variable {h d n m z : ℕ}
variable {i j k c : Site h}
open Trace
variable {a b : Trace h}
variable {T : ℕ → Trace h} {f g : ℕ → Site h}

theorem only_turn {q w d : ℤ} (hd : 0 < d) (hp : 3*d < q)
    (hm : q ∣ w) (hw : w ≠ 0)
    (ha : 0 ≤ q*(q-2*d) + (q-2*d)*w)
    (hb : 0 ≤ q*(q-2*d) - (q+2*d)*w) : w = -q := by
  rcases lt_or_gt_of_ne hw with h|h
  · have hu := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hm)
    by_contra hn
    have hl := mul_neg_of_pos_of_neg (show 0 < q-2*d by omega)
      (show q+w < 0 by omega)
    nlinarith
  have hu := Int.le_of_dvd h hm
  have hl := mul_le_mul_of_nonneg_left hu (show 0 ≤ q+2*d by omega)
  nlinarith [mul_pos hd (show 0 < q by omega)]

theorem Walk.tight (p : Pace h d) (w : Walk d c T) (hn : n = period h*(period h-2*d))
    (he : T n = T 0) (hw : wind (anchor ∘ T) n ≠ 0) :
    wind (anchor ∘ T) n = -(period h:ℤ) ∧
    ∑ z ∈ range n, defect (T z) = (period h:ℤ)*d := by
  have hq : period h ∣ n := ⟨_,hn⟩
  have ht : (n:ℤ) = (period h:ℤ)*((period h:ℤ)-2*d) := by
    have := p.room
    rw [hn,Nat.cast_mul,Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_two]
  obtain ⟨ha,hb,hv⟩ := totals hq he d c
  have hu := sum_nonneg (s := range n) (fun z _ => (w.bounds p z).1)
  have hl := sum_nonneg (s := range n) (fun z _ => (w.bounds p z).2.1)
  rw [ha,ht] at hu
  rw [hb,ht] at hl
  have h₁ := p.pos
  have h₂ := p.room
  have hh := only_turn (by omega) (by omega)
    (multiple (congrArg anchor he)) hw hu hl
  refine ⟨hh,?_⟩
  have hm : ∀ z ∈ range n, negCost d c z (T z) (T (z+1)) = 0 := by
    apply (sum_eq_zero_iff_of_nonneg (fun z _ => (w.bounds p z).1)).mp
    rw [ha,ht,hh]; ring
  rw [sum_eq_zero (fun z hz => (w.bounds p z).2.2 (hm _ hz)),hh] at hv
  linear_combination -hv

end FracDenom.OddPal
