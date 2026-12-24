/-
Completing a doubled graph from any coloring meeting the root demand.
-/
import FracDenom.RootDemandInside

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}

open Neighborhood.Node
variable [DecidableEq Ω] {A B C : Finset Ω} {u : V → ℕ}

variable {L R : V → Finset Ω} {D : V ⊕ W → Finset Ω}


lemma outside [Fintype Ω] (h : ∀ i, D i ⊆ univ \ (A ∪ B)) (v : Node V W) :
    RootDemand.outer D v ⊆ univ \ (A ∪ B) := by
  cases v <;> first | exact empty_subset _ | exact h _

omit [DecidableEq Ω] in
lemma apart (h : ∀ ⦃i j⦄, F.Adj i j → Disjoint (D i) (D j)) {v y}
    (a : (doubled F).Adj v y) :
    Disjoint (RootDemand.outer D v) (RootDemand.outer D y) := by
  cases v <;> cases y <;> simp [adjacent,joined,RootDemand.outer] at a ⊢
  all_goals exact h a

theorem fill [Fintype Ω] (ha : #A = s) (hb : #B = s) (hd : #(A \ B) = d)
    (h : feasible F s (d/2) n) (l : s+(d+1)/2+n ≤ Fintype.card Ω) :
    PairSets (doubled F) a b s A B := by
  obtain ⟨u,t,g,q⟩ := parts h
  obtain ⟨C,L,R,hc,p⟩ := choose ha hb hd g
  have e : n-d/2 ≤ #(univ \ (A ∪ B)) := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    have v := card_sdiff_add_card A B
    omega
  obtain ⟨D,r,m,k⟩ := relocate q (univ \ (A ∪ B)) e
  let J : Node V W → Finset Ω := Neighborhood.inner A B C L R
  let T := (RootDemand.outer D : Node V W → Finset Ω)
  have sep (x y : Node V W) : Disjoint (T x) (J y) :=
    sdiff_disjoint.mono (outside r x) (inside p y)
  refine ⟨⟨fun i => J i ∪ T i,?_,?_⟩,union_empty _,union_empty _⟩
  · intro i
    rw [card_union_of_disjoint (sep i i).symm]
    cases i with
    | a => exact (add_zero _).trans ha
    | b => exact (add_zero _).trans hb
    | c => exact (add_zero _).trans hc
    | left i => exact (congrArg₂ (· + ·) (p.sizeL i) (m (.inl i))).trans (Nat.add_sub_of_le (t i))
    | right i => exact (congrArg₂ (· + ·) (p.sizeR i) (m (.inl i))).trans (Nat.add_sub_of_le (t i))
    | key v => exact (zero_add _).trans (m (.inr v))
  intro i j v
  exact disjoint_union_left.mpr
    ⟨disjoint_union_right.mpr ⟨separate p v,(sep j i).symm⟩,
      disjoint_union_right.mpr ⟨sep i j,apart k v⟩⟩

end FracDenom.RootDemand
