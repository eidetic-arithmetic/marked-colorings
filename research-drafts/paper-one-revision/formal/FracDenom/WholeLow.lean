/-
Two equal lower weights and one higher weight in a factor persist under reordering either lower block.
-/
import FracDenom.WholeAnchor

open Finset
namespace FracDenom.Whole

open Panels Witness
open scoped Classical
variable {U X I K : Type} {κ : X → K} {g : U → K} {v : U → I → X} {m : K → ℕ}
variable {x y z a b u w : U} {i j r o : I} {f f' : Frame U I} {σ τ υ : Equiv.Perm I}
variable {k : K} {S : Finset U}
variable [Fintype U]
variable {Ω : Type} [Fintype I] [Fintype Ω] {L : Finset X → Finset Ω}
variable {t n : ℕ} {F : (U → I) → Finset Ω}
open Merger
variable (p : Color I t κ m L) (q : Packing κ m g v)
include p q

def TwoLow (F : (U → I) → Finset Ω) (x y z : U) (f : Frame U I) (n : ℕ) :=
  one F x f = n ∧ one F y f = n ∧ n < one F z f

omit p q [Fintype U] in
theorem TwoLow.symm (l : TwoLow F x y z f n) : TwoLow F y x z f n :=
  ⟨l.2.1,l.1,l.2.2⟩

theorem keep (h : g x = g z) (k : g y = g z) (d : x ≠ y)
    (l : TwoLow (cube L v) x y z f n) (w : ∀ u, u ≠ x → f' u = f u) :
    TwoLow (cube L v) x y z f' n := by
  obtain ⟨a,b,c⟩ := l
  have e : x ≠ z := by rintro rfl; omega
  have t := (persist p q h e (f':=f') (fun u m _ => w u m)).2 (a.trans_lt c)
  have s := (persist p q (h.trans k.symm) d (f':=f') (f:=f) (fun u m _ => w u m)).1
  have := gap p q h.symm f'
  have := gap p q k.symm f'
  exact ⟨by omega,by omega,by omega⟩

theorem pin (h : g x = g z) (k : g y = g z) (d : x ≠ y)
    (l : TwoLow (cube L v) x y z f n) :
    ∃ o : I, ∀ f' : Frame U I,
      (∀ u, u ≠ x → u ≠ y → u ≠ z → f' u = f u) →
      f' z o = f z o → TwoLow (cube L v) x y z f' n := by
  obtain ⟨o,j⟩ := anchor (system p q) f z
  obtain ⟨a,b,c⟩ := l
  have e : x ≠ z := by rintro rfl; omega
  refine ⟨o,fun f' i eq => ?_⟩
  let F : Frame U I := Function.update f z (f' z)
  have hf := j F (fun _ n => Function.update_of_ne n ..) (by simp [F,eq])
  have r : TwoLow (cube L v) x y z F n :=
    ⟨(hf x).trans a,(hf y).trans b,c.trans_eq (hf z).symm⟩
  let G : Frame U I := Function.update F x (f' x)
  have t := keep p q h k d r (f':=G) fun _ n => Function.update_of_ne n ..
  refine (keep p q k h d.symm t.symm (f':=f') ?_).symm
  intro w m
  by_cases l : w = x
  · simp [G,l]
  by_cases g : w = z
  · simp [G,F,g,e.symm]
  simp [G,F,l,g,i w l m g]

end FracDenom.Whole
