/-
The vertex count and the degree bound of the construction.
-/
import FracDenom.DoublingGraph

open Finset SimpleGraph
namespace FracDenom.Doubling

open EdgeGrid
open scoped Classical
variable {c k t d : ℕ} {Ω V : Type} {G : SimpleGraph V} {x y : V}
variable {Z e f : Finset (Letters c)} {a b i : Letters c} {o : Ω}
variable {l : Ω → Label c}

def factor (c : ℕ) := (Nat.choose (2*c) 3 + 1)*Nat.choose (2*c) 2

theorem parts (c n : ℕ) : Fintype.card (Part c n) = Nat.choose (2*c) n := by
  rw [Fintype.card_subtype]
  have e : univ.filter (fun s : Finset (Letters c) => s.card = n) =
      (univ : Finset (Letters c)).powersetCard n := by ext; simp [mem_powersetCard]
  rw [e,card_powersetCard,card_univ,Fintype.card_fin]

theorem places (c : ℕ) : Fintype.card (Place c) = factor c := by
  rw [Fintype.card_prod,Fintype.card_option,parts,parts]; rfl

theorem order (c : ℕ) (V : Type) [Fintype V] :
    Fintype.card (Nodes c V) = factor c * Fintype.card V := by
  rw [Fintype.card_prod,places,mul_comm]

theorem degree [Finite V] (hc : 3 ≤ c) (p : DegLE G d) :
    DegLE (graph hc G) (factor c*(d+1)-1) := by
  intro x
  have hs : insert x ((graph hc G).neighborSet x) ⊆
      (insert x.1 (G.neighborSet x.1)) ×ˢ (Set.univ : Set (Place c)) := by
    intro y hy
    refine ⟨?_,Set.mem_univ _⟩
    rcases hy with rfl | ⟨a,-⟩ | ⟨a,-⟩
    · exact Set.mem_insert _ _
    · exact .inl a.symm
    exact .inr a
  have he := Set.ncard_le_ncard hs
  rw [Set.ncard_insert_of_notMem (notMem_neighborSet_self _),Set.ncard_prod,
    Set.ncard_insert_of_notMem (notMem_neighborSet_self _),Set.ncard_univ,
    Nat.card_eq_fintype_card,places,mul_comm] at he
  have := he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (p x.1) 1))
  omega

end FracDenom.Doubling
