/-
The palette split is exact, even if some root names have no further memberships.
-/
import FracDenom.RootDemandParts

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}


def kept (m : ℕ) (u : V → ℕ) : Option (V ⊕ W) → ℕ
  | none => m
  | some (.inl i) => u i
  | some (.inr _) => 0

def fresh (s : ℕ) (u : V → ℕ) : Option (V ⊕ W) → ℕ
  | none => 0
  | some i => residual s u i

lemma keep {u : V → ℕ} (h : Serves (ordinary F) u m) :
    Serves (rooted F) (kept m u) m := by
  obtain ⟨Ω,i,L,rfl,p,q⟩ := h
  let A : Option (V ⊕ W) → Finset Ω
    | none => univ
    | some (.inl t) => L t
    | some (.inr _) => ∅
  refine ⟨Ω,i,A,rfl,?_,?_⟩
  · rintro (_|(_|_)) <;> simp [kept,A,p]
  rintro (_|(_|_)) (_|(_|_)) <;> simp [edge,rel,A,sole]
  exact fun e => q e

lemma extra {u : V → ℕ} (h : Serves F (residual s u) j) :
    Serves (rooted F) (fresh s u) j := by
  obtain ⟨Ω,i,L,rfl,p,q⟩ := h
  let A : Option (V ⊕ W) → Finset Ω := (Option.elim · ∅ L)
  refine ⟨Ω,i,A,rfl,?_,?_⟩
  · rintro (_|_) <;> simp [A,fresh,p]
  rintro (_|_) (_|_) <;> simp [edge,rel,A]
  exact fun e => q e

theorem split_iff : feasible F s m (m+j) ↔ partialCost F s m j := by
  constructor
  · intro h
    simpa using parts h
  rintro ⟨u,_,l,r⟩
  apply ((keep l).add (extra r)).decrease
  rintro (_|(_|_)) <;> simp [kept,fresh,demand,residual]
  omega

end FracDenom.RootDemand
