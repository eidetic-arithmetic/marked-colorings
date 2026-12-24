/-
The initial price and the value visible on the common neighbors.
-/
import FracDenom.SharpCurveBase

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}

variable [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]


theorem initial (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k)
    (e : k ≤ r) (p : 1 ≤ r) :
    fracChromaticNumber (graph G H) = r+1 := by
  have hr : 0 < r := by linarith
  apply le_antisymm
  · obtain ⟨s,hs,⟨n,h,v⟩,_⟩ := small_tight_fold G
    obtain ⟨Ω,i,j,f,u,_⟩ := lift_fold H h
    apply (f.ratio hs).trans
    rw [div_le_iff₀ (by positivity),u,Nat.cast_add,v,g]
    exact (by linarith)
  obtain ⟨s,hs,⟨n,⟨Ω,i,rfl,⟨f⟩⟩,v⟩,_⟩ := small_tight_fold (graph G H)
  have bb := lower g l e f
  rw [v] at bb
  have h : 0 ≤ r+k := add_nonneg hr.le (l ▸ sign_value H)
  apply le_of_mul_le_mul_left _ (show 0 < 2*r*(s:ℝ) by positivity)
  linarith only [bb,mul_nonneg h (show 0 ≤ (#(f.colors a \ f.colors b) : ℝ) by positivity)]

theorem visible (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k)
    (e : k ≤ r) (p : 1 ≤ r) :
    fracChromaticNumber (Neighborhood.core (graph G H) a b) = k := by
  let M := Neighborhood.meet (graph G H) a b
  have f (t : M) : ∃ v, t.val = key v := (common G H _).mp t.property
  choose F h using f
  have q : fracChromaticNumber (product G H) = k :=
    (product_value (by rwa [g,l]) (by rw [g]; linarith)).trans l
  rw [← q]
  refine le_antisymm (chi_hom ⟨F,?_⟩)
    (chi_hom ⟨fun i => ⟨key i,trivial,trivial⟩,fun z => z⟩)
  intro x y v
  change (graph G H).Adj x.val y.val at v
  rw [h x,h y] at v
  exact v

end FracDenom.SharpCurve
