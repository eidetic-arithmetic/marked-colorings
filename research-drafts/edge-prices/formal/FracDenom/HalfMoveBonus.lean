/-
A second copy of each selected name and single new names at the first mark.
-/
import FracDenom.HalfMoveData

open Finset SimpleGraph
namespace FracDenom.HalfMove

open scoped Classical
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n z j k m : ℕ}

variable [DecidableEq Ω] {f : Fold G Ω s} {T E H : Finset Ω}

variable {x y : V}


lemma hit {o : T} (w : o ∈ bonus f a b T x) (u : x ≠ b) :
    G.Adj a x ∧ o.val ∈ f.colors x := by
  by_cases t : G.Adj a x
  · exact ⟨t,by simpa [bonus,u,t] using w⟩
  simp [bonus,u,t] at w

lemma neighbor (v : Available f a b T) (e : G.Adj b x) {o : T}
    (w : o ∈ bonus f a b T x) : False :=
  have h := hit w e.ne.symm
  Finset.disjoint_left.mp (v.2.2 x h.1 e) o.property h.2

lemma bonus_sep (v : Available f a b T) (e : G.Adj x y) :
    Disjoint (bonus f a b T x) (bonus f a b T y) := by
  refine Finset.disjoint_left.mpr ?_
  intro o j l
  by_cases k : x = b
  · subst x
    exact neighbor v e l
  by_cases t : y = b
  · subst y
    exact neighbor v e.symm j
  exact Finset.disjoint_left.mp (f.separate e) (hit j k).2 (hit l t).2

omit [DecidableEq Ω] in
lemma single_sep (e : G.Adj x y) : Disjoint (single a m x) (single a m y) := by
  by_cases h : x = a
  · subst x
    simp [single,e.ne.symm]
  simp [single,h]

end FracDenom.HalfMove
