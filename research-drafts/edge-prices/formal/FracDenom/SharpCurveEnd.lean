/-
Sharpness of the fractional edge bound for arbitrary first and second factors.
-/
import FracDenom.SharpCurveValues

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]


theorem endpoint (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k)
    (e : k ≤ r) (p : 1 ≤ r) :
    fracChromaticNumber (graph G H ⊔ edge a b) = r+1+(1/2+k/(2*r)) := by
  have hr : 0 < r := by linarith
  apply le_antisymm
  · have t := Neighborhood.jump_bound
      (show (a : Point V W) ≠ b by simp) (initial g l e p) (by linarith)
    rw [visible g l e p,add_sub_cancel_right] at t
    linarith
  obtain ⟨s,hs,⟨n,h,v⟩,_⟩ := small_tight_fold (graph G H ⊔ edge a b)
  have t := from_count g l e ((pairCount.join_iff (by simp)).mpr h)
  rw [Nat.cast_zero,sub_zero,v] at t
  have i : (0:ℝ) < s := by exact_mod_cast hs
  suffices u : 2*r*(r+1) + (r+k) ≤ 2*r*fracChromaticNumber (graph G H ⊔ edge a b) by
    have nr : r ≠ 0 := ne_of_gt hr
    field_simp
    linarith
  apply le_of_mul_le_mul_right _ i
  linarith

end FracDenom.SharpCurve
