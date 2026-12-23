/-
Any coloring at or below the threshold would produce unboundedly many palettes of excess one.
-/
import FracDenom.OrbitForbid

open Finset SimpleGraph
namespace FracDenom.Orbit


open Rings (arc mem_arc arc_card self_mem)
variable {p : Band} {a b n s r t L : ℕ} {x y : Color p} {i j : Site p}
variable {I : Type} [DecidableEq I] {D : I → ℕ} {k l : I} {E : Finset ℕ}


omit [DecidableEq I] in
theorem graph_strict [Fintype I] (hs : 0 < s) (hu : HasFold (graph p D) s n) :
    p.q*s < p.h*n := by
  by_contra! hn
  let r := univ.sup D + 1
  have hb : univ.sup D < r*s := Nat.le_mul_of_pos_right r hs
  have he : HasFold (graph p D) p.m p.n := by
    simpa only [fold,size,mul_zero,add_zero] using (palette_iff p D 0).mpr (Or.inl rfl)
  have hv : HasFold (graph p D) (p.h*s) (p.q*s) := (hu.mul p.h).pad hn
  have hh := he.add (hv.mul r)
  rw [mul_left_comm r p.h,mul_left_comm r p.q] at hh
  rcases (palette_iff p D (r*s)).mp hh with e|⟨k,hk⟩
  · omega
  have := Finset.le_sup (f := D) (mem_univ k)
  omega

theorem strict_trial [Fintype I] [Nonempty I] (hs : 0 < s) (hu : HasFold (trial p D E) s n) :
    budget p s ≤ n := by
  obtain ⟨Ω,_,hn,⟨F⟩⟩ := hu
  exact fits.mpr (graph_strict (D := D) hs ⟨Ω,inferInstance,hn,⟨F.pull
    (fun X => enter E X.1 X.2) (fun _ _ => enter_hom E)⟩⟩)

end FracDenom.Orbit
