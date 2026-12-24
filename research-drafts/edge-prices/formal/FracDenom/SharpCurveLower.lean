/-
A lower bound at every integral fold.
-/
import FracDenom.SharpCurveSum

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

variable [Fintype Ω] [DecidableEq Ω]


theorem lower (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k) (e : k ≤ r)
    (f : Fold (graph G H) Ω s) :
    2*r*((r+1)*s) + (r+k)*#(f.colors a \ f.colors b) ≤ 2*r*Fintype.card Ω := by
  obtain ⟨w,p⟩ := exists_weights G
  obtain ⟨z,q⟩ := exists_weights H
  let C (o : Ω) (v : Point V W) := o ∈ f.colors v
  have v (o : Ω) : Free (graph G H) (C o) :=
    fun _ _ i j u => Finset.disjoint_left.mp (f.separate u) i j
  have b1 : ∑ o, mass w (X (C o)) = r*s := by
    rw [← g,← p.value]
    exact sum_lists w (fun i => f.colors (.left i)) (fun _ => f.size _)
  have b2 : ∑ o, mass w (Y (C o)) = r*s := by
    rw [← g,← p.value]
    exact sum_lists w (fun i => f.colors (.right i)) (fun _ => f.size _)
  have b3 : ∑ o, mass (tensor w z) (Z (C o)) = (r*k)*s := by
    rw [← g,← l,← p.value,← q.value,← total]
    exact sum_lists _ (fun i => f.colors (.key i)) (fun _ => f.size _)
  have b4 : ∑ o, bit (C o c) = s := by simpa only [C,f.size] using sum_bits (f.colors c)
  have b5 : ∑ o, bit (C o a ∨ C o b) = (#(f.colors a \ f.colors b) : ℝ)+s := by
    have j := card_sdiff_add_card (f.colors a) (f.colors b)
    rw [f.size] at j
    simpa only [C,← j,Nat.cast_add] using sum_union (f.colors a) (f.colors b)
  have u := sum_le_sum (s := univ) (fun o _ => certificate p q g l e (v o))
  simp only [sum_add_distrib,← mul_sum,b1,b2,b3,b4,b5,sum_const,card_univ,nsmul_eq_mul] at u
  linarith only [u]

end FracDenom.SharpCurve
