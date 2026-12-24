/-
Separation and overlap in the original part of the palette.
-/
import FracDenom.HalfMoveData

open Finset SimpleGraph
namespace FracDenom.HalfMove

open scoped Classical
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n z j k m : ℕ}

variable [DecidableEq Ω] {f : Fold G Ω s} {T E H : Finset Ω}

variable {x y : V}


lemma covered (h : x ≠ a) : kept f a b T E H x ⊆ f.colors x := by
  by_cases w : x = b
  · subst x
    simp [kept,h]
  by_cases v : G.Adj a x <;> simp [kept,h,w,v]

lemma touch (v : Data f a b T E H m) (p : G.Adj a x) :
    Disjoint (kept f a b T E H a) (kept f a b T E H x) := by
  have u : x ≠ b := fun e => v.missing (e ▸ p)
  simp only [kept,p.ne.symm,u,p,↓reduceIte]
  exact disjoint_union_left.mpr
    ⟨(f.separate p).mono sdiff_subset sdiff_subset,sdiff_disjoint.symm⟩

lemma kept_sep (v : Data f a b T E H m) (e : G.Adj x y) :
    Disjoint (kept f a b T E H x) (kept f a b T E H y) := by
  by_cases k : x = a
  · subst x
    exact touch v e
  by_cases t : y = a
  · subst y
    exact (touch v e.symm).symm
  exact (f.separate e).mono (covered k) (covered t)

lemma spent (v : Data f a b T E H m) :
    #(kept f a b T E H a ∩ kept f a b T E H b) = f.joint a b - (2*#T+m) := by
  have u : kept f a b T E H a ∩ kept f a b T E H b =
      (f.colors a ∩ f.colors b) \ (E ∪ H) := by
    ext o
    have t : o ∈ T → o ∉ f.colors b := fun h => Finset.disjoint_left.mp v.outside.2.1 h
    simp only [kept,v.distinct.symm,↓reduceIte,mem_inter,mem_union,mem_sdiff]
    tauto
  rw [u,card_sdiff_of_subset (union_subset v.left v.right),card_union_of_disjoint v.apart,
    v.first,v.second,Fold.joint]
  omega

end FracDenom.HalfMove
