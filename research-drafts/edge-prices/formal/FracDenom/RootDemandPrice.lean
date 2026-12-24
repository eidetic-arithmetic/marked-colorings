/-
The minimum weighted price and its two endpoints.
-/
import FracDenom.RootDemandRoot

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}


lemma without : feasible F s 0 n ↔ HasFold F s n := by
  constructor
  · rintro ⟨Ω,i,L,rfl,p,q⟩
    exact constant.mp ⟨Ω,i,fun j => L (some j),rfl,fun i => p (some i),fun _ _ h => q h⟩
  rintro ⟨Ω,i,rfl,⟨f⟩⟩
  let L : Option (V ⊕ W) → Finset Ω := (Option.elim · ∅ f.colors)
  refine ⟨Ω,i,L,rfl,?_,?_⟩
  · intro x
    cases x <;> simp [L,demand,f.size]
  intro x y
  cases x <;> cases y <;> simp [L,edge,rel]
  exact fun e => f.separate e

lemma pad (h : feasible F s m n) (l : n ≤ t) : feasible F s m t := by
  obtain ⟨L,_,p,q⟩ := relocate h (univ : Finset (Fin t)) (by simpa using l)
  exact ⟨_,inferInstance,L,Fintype.card_fin _,fun i => (p i).ge,q⟩

noncomputable def price (F : SimpleGraph (V ⊕ W)) (s m : ℕ) :=
  sInf {n | feasible F s m n}

lemma limit (h : feasible F s m n) : price F s m ≤ n :=
  Nat.sInf_le (s := {n | feasible F s m n}) h

variable [Fintype V] [Fintype W]

theorem has (F : SimpleGraph (V ⊕ W)) (s m : ℕ) : feasible F s m (price F s m) :=
  Nat.sInf_mem (s := {n | feasible F s m n})
    ⟨_,increase (without.mpr (foldPrice.has F s)) m⟩

theorem iff_le : feasible F s m n ↔ price F s m ≤ n :=
  ⟨limit,pad (has F s m)⟩

theorem flat (F : SimpleGraph (V ⊕ W)) (s : ℕ) : price F s 0 = foldPrice F s :=
  le_antisymm (limit (without.mpr (foldPrice.has F s))) (without.mp (has F s 0)).bound

theorem full (F : SimpleGraph (V ⊕ W)) (s : ℕ) : price F s s = foldPrice (rooted F) s :=
  le_antisymm (limit (diagonal.mpr (foldPrice.has _ s))) (diagonal.mp (has F s s)).bound

theorem step (F : SimpleGraph (V ⊕ W)) (s m : ℕ) :
    price F s (m+1) = price F s m ∨ price F s (m+1) = price F s m+1 := by
  have l := limit (increase (has F s m) (m+1))
  have u := limit (increase (has F s (m+1)) m)
  omega

end FracDenom.RootDemand
