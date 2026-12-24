/-
A single multiplier gives exact finite lists simultaneously at all rational distances.
-/
import FracDenom.SharpCurveEnd

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}


variable {x y : V} {p q : ℝ}

theorem interpolate (u : pairCount G x y s n s) (v : pairCount G x y t d 0)
    (hs : 0 < s) (ht : 0 < t) (e : (n:ℝ) = p*s) (l : (d:ℝ) = (p+q)*t) :
    ∃ M : ℕ, 0 < M ∧ ∀ j i : ℕ, i ≤ j →
      ∃ b, pairCount G x y (M*j) b (M*(j-i)) ∧
        (b : ℝ) = p*(M*j : ℕ)+q*(M*i : ℕ) := by
  refine ⟨s*t,by positivity,fun j i h => ?_⟩
  have f := (Neighborhood.repeat_count u (t*(j-i))).add (Neighborhood.repeat_count v (s*i))
  rw [mul_zero,add_zero,show t*(j-i)*s = s*t*(j-i) by ring,
    show s*t*(j-i)+s*i*t = s*t*j by
      rw [show s*i*t = s*t*i by ring,← mul_add,Nat.sub_add_cancel h]] at f
  refine ⟨_,f,?_⟩
  push_cast [h]
  rw [e,l]
  ring

theorem attainable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k) (e : k ≤ r) (p : 1 ≤ r) :
    ∃ M : ℕ, 0 < M ∧ ∀ j i : ℕ, i ≤ j →
      ∃ n, pairCount (graph G H) a b (M*j) n (M*(j-i)) ∧
        (n : ℝ) = (r+1)*(M*j : ℕ)+(1/2+k/(2*r))*(M*i : ℕ) := by
  obtain ⟨s,hs,⟨n,h,v⟩,_⟩ := small_tight_fold G
  obtain ⟨t,ht,⟨d,u,w⟩,_⟩ := small_tight_fold (graph G H ⊔ edge a b)
  rw [endpoint g l e p] at w
  exact interpolate (lift_fold H h) ((pairCount.join_iff (by simp)).mpr u) hs ht
    (by rw [Nat.cast_add,v,g]; ring) w

end FracDenom.SharpCurve
