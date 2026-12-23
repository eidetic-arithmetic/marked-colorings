/-
Retractions of a vertex sum do not increase distances. This permits
a second family of ports to be installed without reducing girth.
-/
import FracDenom.DistantPrice
import FracDenom.GirthChain

open SimpleGraph Finset
namespace FracDenom.Distant
open Girth Series ColoringTransport

variable {U V W : Type} {G : SimpleGraph U} {H : SimpleGraph W} {T : SimpleGraph V}
    {g d c : ℕ} {r : V → U} {e : U ↪ V} {x y : V} {a : U} {b : W}

theorem retract_far (h : Side G T e r) (hp : Far G g (r x) (r y)) : Far T g x y := by
  intro w
  suffices ∃ q : G.Walk (r x) (r y), q.length ≤ w.length by
    obtain ⟨q,hq⟩ := this
    exact (hp q).trans hq
  clear hp
  induction w with
  | nil => exact ⟨.nil,le_rfl⟩
  | cons f w ih =>
    obtain ⟨q,hq⟩ := ih
    rcases h.step f with he|⟨he,_⟩
    · exact ⟨q.copy he.symm rfl,by simpa using hq.trans (Nat.le_succ _)⟩
    · exact ⟨q.cons he,by simpa using Nat.succ_le_succ hq⟩

def first {W : Type} (a : U) (b : W) : Vertex U b → U := Sum.elim id (fun _ => a)
def second {U : Type} (b : W) : Vertex U b → W := Sum.elim (fun _ => b) Subtype.val

variable [DecidableEq W]

theorem forget (a : U) (b w : W) : first a b (right a b w) = a := by
  by_cases h : w = b <;> simp [right,first,h]

theorem retain (a : U) (b w : W) : second b (right a b w) = w := by
  by_cases h : w = b <;> simp [right,second,h]

theorem left_far {u v : Vertex U b} (h : Far G g (first a b u) (first a b v)) :
    Far (Series.graph G H a b) g u v :=
  retract_far (Girth.side (G := G) (H := H) (k := right a b) (r := first a b) (f := left U b) (fun _ => rfl) a (forget a b)) h

theorem right_far {u v : Vertex U b} (h : Far H g (second b u) (second b v)) :
    Far (Series.graph G H a b) g u v := by
  refine retract_far (e := right a b) ?_ h
  rw [Series.graph,sup_comm]
  exact Girth.side (f := right a b) (retain a b) b (fun _ => rfl)

variable [Fintype U] [DecidableEq U] [Fintype W] {z : ℝ}

omit [DecidableEq U] in
theorem sum_degree (hg : DegLE G d) (hh : DegLE H c) :
    DegLE (Series.graph G H a b) (d+c) :=
  Series.degree (DegLE.of_le (Nat.le_add_right ..) hg)
    (DegLE.of_le (Nat.le_add_left ..) hh) (Nat.add_le_add (hg _) (hh _))

theorem sum_tight (hg : ∀ f : FracColoring G, f.weight = z → ∀ x, f.TightAt x)
    (hh : ∀ f : FracColoring H, f.weight = z → ∀ x, f.TightAt x)
    (f : FracColoring (Series.graph G H a b)) (hf : f.weight = z) (v) : f.TightAt v := by
  rcases Series.cover a b v with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact tight_map hg (one ..) f hf i
  · exact tight_map hh (two ..) f hf i

theorem sum_lower (hg : z ≤ fracChromaticNumber G) :
    z ≤ fracChromaticNumber (Series.graph G H a b) := by
  apply le_fracChromaticNumber
  intro f
  let l := one G H a b
  exact hg.trans ((fracChromaticNumber_le (pullFrac l (fun e => l.map_adj e) f)).trans_eq
    (pullFrac_weight _ _ _))

end FracDenom.Distant
