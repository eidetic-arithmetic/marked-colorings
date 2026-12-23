/-
A winding is a multiple of the period. The waiting times
telescope once the initial and final phases agree.
-/
import FracDenom.OrbitBounds

open Finset SimpleGraph
namespace FracDenom.Orbit

variable {p : Band} {d n m z : ℕ}
variable {i j k c : Site p}
open Trace
variable {a b : Trace p}
variable {T : ℕ → Trace p} {f g : ℕ → Site p}

def wind (f : ℕ → Site p) (n : ℕ) : ℤ := ∑ z ∈ range n, jump (f z) (f (z+1))

theorem jump_cast (i j : Site p) : (jump i j : Site p) = j-i := by
  unfold jump
  split <;> simp

theorem wind_cast (f : ℕ → Site p) (n : ℕ) : (wind f n : Site p) = f n-f 0 := by
  unfold wind
  rw [Int.cast_sum]
  simp_rw [jump_cast]
  exact sum_range_sub _ _

theorem multiple (he : f n = f 0) : (p.q:ℤ) ∣ wind f n :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by rw [wind_cast,he,sub_self])

theorem same_wait (hn : p.q ∣ n) (c : Site p) (d : ℕ) (i : Site p) :
    wait d c n i = wait d c 0 i := by
  obtain ⟨m,rfl⟩ := hn
  simp [wait,phase]

theorem ends (hn : p.q ∣ n) (he : T n = T 0) (d : ℕ) (c : Site p) :
    C d c n (T n) = C d c 0 (T 0) ∧ D d c n (T n) = D d c 0 (T 0) ∧
    W d c n (T n) = W d c 0 (T 0) := by
  rw [he]
  cases T 0 <;> simp only [C,D,W,same_wait hn,and_self]

theorem sum_change (P : ℕ → Trace p → ℤ) (he : P n (T n) = P 0 (T 0)) :
    ∑ z ∈ range n, (P (z+1) (T (z+1)) - P z (T z)) = 0 := by
  rw [sum_range_sub (fun z => P z (T z)),he,sub_self]

theorem totals (hn : p.q ∣ n) (he : T n = T 0) (d : ℕ) (c : Site p) :
    (∑ z ∈ range n, negCost d c z (T z) (T (z+1))) =
      n + (length p d:ℤ)*wind (anchor ∘ T) n ∧
    (∑ z ∈ range n, posCost d c z (T z) (T (z+1))) =
      n - (2*(p.q:ℤ)-length p d)*wind (anchor ∘ T) n ∧
    (∑ z ∈ range n, balance d c z (T z) (T (z+1))) =
      (∑ z ∈ range n, defect (T z)) + d*wind (anchor ∘ T) n := by
  obtain ⟨hC,hD,hW⟩ := ends hn he d c
  have hc := sum_change (C d c) hC
  have hd := sum_change (D d c) hD
  have hw := sum_change (W d c) hW
  simp only [wind,Function.comp_apply,negCost,posCost,balance,sum_sub_distrib,
    sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one] at hc hd hw ⊢
  omega

end FracDenom.Orbit
