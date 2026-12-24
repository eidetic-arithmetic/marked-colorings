/-
The unjoined graph costs exactly one more unit than the first factor.
-/
import FracDenom.SharpCurveLower

open Finset SimpleGraph
namespace FracDenom.SharpCurve

open scoped Classical
open Neighborhood.Node ProductDual
variable {V W Ω : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r k : ℝ}
    {w : V → ℝ} {z : W → ℝ} {s n d t : ℕ}

variable {P : Point V W → Prop}


def layers (f : Fold G Ω s) : Option V → Finset (Fin s ⊕ Ω)
  | none => univ.disjSum ∅
  | some i => (∅ : Finset (Fin s)).disjSum (f.colors i)

lemma top_disjoint (f : Fold G Ω s) (i : V) :
    Disjoint (layers f none) (layers f (some i)) := by
  refine Finset.disjoint_left.mpr ?_
  rintro (u | u) <;> simp [layers]

lemma side_disjoint (f : Fold G Ω s) {i j : V} (h : G.Adj i j) :
    Disjoint (layers f (some i)) (layers f (some j)) := by
  refine Finset.disjoint_left.mpr ?_
  rintro (u | u) <;> simp [layers]
  exact fun p => Finset.disjoint_left.mp (f.separate h) p

def lift (H : SimpleGraph W) (f : Fold G Ω s) : Fold (graph G H) (Fin s ⊕ Ω) s where
  colors v := layers f (Neighborhood.row Prod.fst v)
  size v := by cases v <;> simp [Neighborhood.row,layers,f.size]
  separate i j h := by
    cases i <;> cases j <;> simp [adj,relation,Neighborhood.row] at h ⊢
    all_goals first | exact top_disjoint f _ | exact (top_disjoint f _).symm |
      exact side_disjoint f h | exact side_disjoint f h.1

theorem lift_fold (H : SimpleGraph W) (h : HasFold G s n) :
    pairCount (graph G H) a b s (s+n) s := by
  obtain ⟨Ω,i,rfl,⟨f⟩⟩ := h
  refine ⟨_,inferInstance,inferInstance,lift H f,by simp,?_⟩
  intro _
  exact (lift H f).joint_full.mpr rfl

lemma from_count [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (g : fracChromaticNumber G = r) (l : fracChromaticNumber H = k) (e : k ≤ r)
    (u : pairCount (graph G H) a b s n t) :
    2*r*((r+1)*s) + (r+k)*((s:ℝ)-t) ≤ 2*r*n := by
  obtain ⟨Ω,i,j,f,rfl,v⟩ := u
  have h := card_sdiff_add_card_inter (f.colors a) (f.colors b)
  rw [f.size,show #(f.colors a ∩ f.colors b) = t from v ()] at h
  have p : (#(f.colors a \ f.colors b) : ℝ) + t = s := by exact_mod_cast h
  rw [← eq_sub_of_add_eq p]
  exact lower g l e f

end FracDenom.SharpCurve
