/-
Decomposing a root coloring according to which names meet the root.
-/
import FracDenom.RootDemandPrice

open Finset SimpleGraph
namespace FracDenom.RootDemand

open scoped Classical
open Neighborhood
variable {V W Ω : Type} {F : SimpleGraph (V ⊕ W)} {s n m j d t : ℕ}


def ordinary (F : SimpleGraph (V ⊕ W)) :=
  F.comap (Sum.inl : V → V ⊕ W)

def residual (s : ℕ) (u : V → ℕ) : V ⊕ W → ℕ
  | .inl i => s-u i
  | .inr _ => s

def partialCost (F : SimpleGraph (V ⊕ W)) (s m j : ℕ) :=
  ∃ u : V → ℕ, (∀ i, u i ≤ s) ∧ Serves (ordinary F) u m ∧ Serves F (residual s u) j

theorem parts (h : feasible F s m n) : partialCost F s m (n-m) := by
  obtain ⟨L,_,p,q⟩ := relocate h (univ : Finset (Fin n)) (by simp)
  let B := L none
  have v : #B = m := p _
  let u (i : V) := #(L (some (.inl i)) ∩ B)
  have e (i : V ⊕ W) : #(L (some i)) = s := p _
  refine ⟨u,fun i => (card_le_card inter_subset_left).trans_eq (e _),?_,?_⟩
  · rw [← v]
    exact portion B (fun i => L (some (.inl i))) (fun _ => le_rfl) (fun _ _ a => q a)
  have j : #(univ \ B) = n-m := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,v]
  rw [← j]
  apply portion (univ \ B) (fun i => L (some i)) _ (fun _ _ a => q a)
  intro i
  have k : L (some i) ∩ (univ \ B) = L (some i) \ B := by ext; simp
  rw [k]
  cases i with
  | inl t =>
    have z := card_sdiff_add_card_inter (L (some (.inl t))) B
    rw [e] at z
    simp only [residual,u]
    omega
  | inr w =>
    have d : Disjoint (L (some (.inr w))) B := q trivial
    rw [sdiff_eq_self_of_disjoint d,e]
    exact le_rfl

end FracDenom.RootDemand
