/-
A graph with a root of variable demand, with its non-neighbors and neighbors named separately.
-/
import FracDenom.NeighborhoodJoin

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}


def sole : V ⊕ W → Prop
  | .inl _ => False
  | .inr _ => True

def rel (F : SimpleGraph (V ⊕ W)) : Option (V ⊕ W) → Option (V ⊕ W) → Prop
  | none, none => False
  | none, some v | some v, none => sole v
  | some i, some j => F.Adj i j

def rooted (F : SimpleGraph (V ⊕ W)) : SimpleGraph (Option (V ⊕ W)) where
  Adj := rel F
  symm := by
    constructor
    intro x y
    cases x <;> cases y <;> simp [rel,adj_comm]
  loopless := by
    constructor
    intro x
    cases x <;> simp [rel]

lemma edge (x y) : (rooted F).Adj x y ↔ rel F x y := Iff.rfl

def demand (s m : ℕ) : Option (V ⊕ W) → ℕ
  | none => m
  | some _ => s

def feasible (F : SimpleGraph (V ⊕ W)) (s m n : ℕ) : Prop :=
  Serves (rooted F) (demand s m) n

lemma diagonal : feasible F s s n ↔ HasFold (rooted F) s n := by
  have e : (demand s s : Option (V ⊕ W) → ℕ) = fun _ => s := by
    funext i
    cases i <;> rfl
  rw [feasible,e,constant]

lemma root_only (F : SimpleGraph (V ⊕ W)) (m : ℕ) : feasible F 0 m m := by
  let L : Option (V ⊕ W) → Finset (Fin m) := fun u => if u = none then univ else ∅
  refine ⟨_,inferInstance,L,Fintype.card_fin _,?_,?_⟩
  · intro i
    cases i <;> simp [demand,L]
  intro i j
  cases i <;> cases j <;> simp [edge,rel,L]

lemma increase (p : feasible F s j n) (m : ℕ) : feasible F s m (n+(m-j)) := by
  have h : Serves (rooted F) (demand s j) n := p
  apply (h.add (root_only F (m-j))).decrease
  intro i
  cases i <;> simp [demand]
  omega

lemma enough (p : feasible F s m n) : m ≤ n := by
  obtain ⟨Ω,i,L,rfl,a,_⟩ := p
  exact (a none).trans (card_le_univ _)

end FracDenom.RootDemand
