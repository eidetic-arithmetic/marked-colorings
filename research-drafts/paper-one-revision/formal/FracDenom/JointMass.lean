/-
A fixed count at tight folds forces the corresponding mass at every
real coloring on the same weight slice with exact unit coverage.
-/
import FracDenom.CircleCoverage
import FracDenom.CircleTwins

open Finset SimpleGraph
namespace FracDenom
open LPBasis

variable {V Ω : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {p k s u v : ℕ} {a b : V}

theorem Fold.fractional_event [Fintype Ω] [DecidableEq Ω] (f : Fold G Ω s)
    (hs : 0 < s) (a b : V) :
    eventMass (f.fractional hs).w {a} {b} = (f.joint a b : ℝ)/s := by
  simp only [eventMass,fractional,← Finset.sum_div,← Nat.cast_sum,f.sum_mult (MeetsBoth {a} {b})]
  have he : (univ.filter fun o => MeetsBoth {a} {b} (f.cls o)) = f.colors a ∩ f.colors b := by
    ext o; simp [MeetsBoth,Finset.Nonempty]
  rw [he,joint]

theorem event_mixtures (A B : Finset V) (r : ℝ) :
    Mixtures (fun w => eventMass w A B = r) := by
  intro x y hx hy u v _ _ e
  unfold eventMass at *
  rw [sum_add_distrib,← mul_sum,← mul_sum,hx,hy,← add_mul,e,one_mul]

theorem mass_of_joint (hk : 0 < k) (hv : 0 < v)
    (he : ∀ {Ω : Type} [Fintype Ω] [DecidableEq Ω] {t : ℕ},
      ∀ f : Fold G Ω (k*t), Fintype.card Ω = p*t → f.joint a b * v = u * (k*t))
    (f : FracColoring G) (hf : f.weight = (p:ℝ)/k) (ht : ∀ x, f.TightAt x) :
    eventMass f.w {a} {b} = (u:ℝ)/v := by
  apply f.induction_at_weight hk hf (event_mixtures _ _ _)
  intro g H _ q hq _ hc
  have hs := Nat.mul_pos hk hq
  have hn : ((k*q:ℕ):ℝ)*g.weight = ((p*q:ℕ):ℝ) := by
    rw [H.same,hf]
    push_cast
    field_simp
  obtain ⟨l,hl⟩ := cleared_fold hs hc hn (fun x => H.tight x (ht x))
  rw [← hl,l.fractional_event,div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast he l (Fintype.card_fin _)

theorem Rings.Covered.tight [NeZero p] (z : Rings.Covered p k G)
    (h : Rings.Ratio p k) (f : FracColoring G) (hf : f.weight = (p:ℝ)/k) (x : V) :
    f.TightAt x := by
  obtain ⟨a,i,rfl⟩ := z x
  exact Rings.tight_image h a f hf i

end FracDenom
