/-
The two tests at complementary ratios cost exactly 5t+2 at t.
The savings at the common period eliminate all excess there.
-/
import FracDenom.FareySplit

open Finset
namespace FracDenom.Farey
open Rings Swing Atoms Interpolation

variable {p k t m n s c : ℕ} {f : ℕ → ℕ}

theorem ceiling (ht : 0 < t) (n s : ℕ) : t*roundUp n t s < n*s+t := by
  unfold roundUp
  rw [mul_comm]
  exact (Nat.div_mul_le_self ..).trans_lt (by omega)

theorem off_pair (ht : 0 < t) (hs : n+m = 5*t) (s : ℕ) :
    roundUp n t s + roundUp m t s ≤ 5*s+1 := by
  have hl := Nat.add_lt_add (ceiling ht n s) (ceiling ht m s)
  rw [← mul_add,add_add_add_comm,← add_mul,hs,show 5*t*s = t*(5*s) by ring] at hl
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  rwa [show t*(5*s+1).succ = t*(5*s)+(t+t) by rw [Nat.succ_eq_add_one]; ring]

theorem on_pair (d : Stars.Pair p k n t) (hs : n+m = 5*t) :
    p+roundUp m t k ≤ 5*k := by
  have hm := ceiling d.small.den m k
  have he := congrArg (fun a => a*k) hs
  rw [add_mul,d.gap,show 5*t*k=t*(5*k) by ring,mul_comm p t] at he
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := t)
  rw [mul_add,Nat.mul_succ]
  omega

theorem repeat_price (hf : Price f) (hk : f k ≤ c*k) (hs : k ∣ s) : f s ≤ c*s := by
  obtain ⟨V,i,G,h⟩ := hf
  obtain ⟨u,rfl⟩ := hs
  rw [← h,mul_comm k u]
  apply ((foldPrice.series G).mult_le u k).trans
  rw [h,mul_left_comm c u]
  exact Nat.mul_le_mul_left _ hk

theorem test (ht : 1 < t) (hk : 2*t < k) (hc : Nat.Coprime k t) (hv : 5 ≤ c) :
    Price (bump (Atoms.base c (multiples k)) t) := by
  obtain ⟨p,n,m,d,r,hs⟩ := split ht hk hc
  obtain ⟨g,hg,hl,he,hu,_⟩ := Windows.stay d
  have hh := hg.add (show Price (cost m t) from Five.transfer r)
  have hp := multiples_first (show 0 < k by omega)
  refine isolate hp (by omega) hv (by omega) (by omega) hh ?_ ?_
  · rw [he,at_fold r]
    omega
  intro s hx
  rw [Atoms.base]
  by_cases h : s ∈ multiples k
  · rw [gap_iff.mpr h,add_zero]
    refine repeat_price hh ?_ h
    simp only [cost,show k ≠ t by omega,ite_false,add_zero]
    exact (Nat.add_le_add_right hu _).trans (on_pair d hs)
  rw [gap_one h]
  refine (Nat.add_le_add_right (hl s) (cost m t s)).trans ?_
  simpa [cost,hx] using off_pair r.den hs s

end FracDenom.Farey
