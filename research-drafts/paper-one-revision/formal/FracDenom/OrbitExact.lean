/-
A nonzero turn in the allotted time is necessarily negative.
All steps attain equality, so the short traces are counted exactly.
-/
import FracDenom.OrbitSum

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
variable {T : ℕ → Trace p} {f g : ℕ → Site p}

theorem only_turn {q w k : ℤ} (hd : 0 < k) (hp : k < q)
    (hm : q ∣ w) (hw : w ≠ 0)
    (ha : 0 ≤ q*k + k*w) (hb : 0 ≤ q*k - (2*q-k)*w) : w = -q := by
  rcases lt_or_gt_of_ne hw with h|h
  · have hu := Int.le_of_dvd (neg_pos.mpr h) (dvd_neg.mpr hm)
    by_contra hn
    have hl := mul_neg_of_pos_of_neg hd (show q+w < 0 by omega)
    nlinarith
  have hu := Int.le_of_dvd h hm
  have hl := mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*q-k by omega)
  nlinarith [mul_lt_mul_of_pos_left hp (show 0 < q by omega)]

theorem Walk.tight (v : Pace p d) (w : Walk d c T) (hn : n = p.q*length p d)
    (he : T n = T 0) (hw : wind (anchor ∘ T) n ≠ 0) :
    wind (anchor ∘ T) n = -(p.q:ℤ) ∧
    ∑ z ∈ range n, defect (T z) = (p.q:ℤ)*d := by
  have hq : p.q ∣ n := ⟨_,hn⟩
  have ht : (n:ℤ) = (p.q:ℤ)*(length p d:ℤ) := by
    rw [hn,Nat.cast_mul]

  obtain ⟨ha,hb,hv⟩ := totals hq he d c
  have hu := sum_nonneg (s := range n) (fun z _ => (w.bounds v z).1)
  have hl := sum_nonneg (s := range n) (fun z _ => (w.bounds v z).2.1)
  rw [ha,ht] at hu
  rw [hb,ht] at hl
  have h₁ := v.pos
  have h₂ := v.room
  have hh := only_turn (k := length p d) (by omega) (by exact_mod_cast length_lt p d)
    (multiple (congrArg anchor he)) hw hu hl
  refine ⟨hh,?_⟩
  have hm : ∀ z ∈ range n, negCost d c z (T z) (T (z+1)) = 0 := by
    apply (sum_eq_zero_iff_of_nonneg (fun z _ => (w.bounds v z).1)).mp
    rw [ha,ht,hh]; ring
  rw [sum_eq_zero (fun z hz => (w.bounds v z).2.2 (hm _ hz)),hh] at hv
  linear_combination -hv

end FracDenom.Orbit
