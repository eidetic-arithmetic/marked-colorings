/-
Rounded graph prices decreasing to the first strict budget at each positive fold.
-/
import FracDenom.HigherCut

open Finset SimpleGraph
namespace FracDenom.Higher


open Levels Swing Interpolation
variable {f g h u v : ℕ → ℕ} {c s t k p B d n : ℕ} {E : Finset ℕ}

open Rings

def ceiling (c k : ℕ) := roundUp (c*k+1) k

theorem ceiling_price (hc : 3 ≤ c) (hk : 0 < k) : Price (ceiling c k) :=
  Price.round hk (Nat.lt_succ_of_le (Nat.mul_le_mul_right k (by omega)))

theorem ceiling_test (hk : 0 < k) :
    ceiling c k s ≤ c*s+d ↔ s ≤ k*d := by
  rw [ceiling,rounded hk,add_mul,one_mul,mul_add k,mul_left_comm k c s,mul_assoc]
  omega

theorem ceiling_above (hk : 0 < k) (hs : 0 < s) : c*s < ceiling c k s := by
  have := (ceiling_test (c:=c) (s:=s) (d:=0) hk)
  simp at this
  omega

theorem ceiling_floor (hk : 0 < k) : Floor c (ceiling c k) := by
  intro s
  rcases eq_zero_or_pos s with rfl|z
  · simp
  exact (ceiling_above hk z).le

theorem ceiling_prefix (hk : 0 < k) (hs : 0 < s) (l : s ≤ k) :
    ceiling c k s = c*s+1 :=
  ((ceiling_test hk).mpr (by simpa using l)).antisymm (ceiling_above hk hs)

theorem reverse (hp : 0 < p) (h : p ≤ k) : ceiling c k ≤ ceiling c p := by
  intro s
  obtain ⟨d,w⟩ := Nat.exists_eq_add_of_le (ceiling_floor (c:=c) hp s)
  rw [w,ceiling_test (hp.trans_le h)]
  exact ((ceiling_test hp).mp w.le).trans (Nat.mul_le_mul_right d h)

theorem enough (hf : Price f) (hl : Floor c f) (n : ¬Levels.Touch c f) :
    ∃ p > 0, ceiling c p ≤ f := by
  classical
  obtain ⟨V,i,G,he⟩ := hf
  obtain ⟨p,hp,ht,-⟩ := small_tight_fold G
  have hh : c*p+1 ≤ f p :=
    lt_of_le_of_ne (hl p) (fun e => n ⟨p,hp,e.symm⟩)
  refine ⟨p,hp,fun s => (rounded hp).mpr ?_⟩
  have w := (foldPrice.series G).mult_le p s
  rw [mul_comm p s,foldPrice.mult ht,he,he] at w
  rw [mul_comm]
  exact (Nat.mul_le_mul_left s hh).trans w

end FracDenom.Higher
