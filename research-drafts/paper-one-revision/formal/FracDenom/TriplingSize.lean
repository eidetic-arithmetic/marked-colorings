/-
Exact order and a bound on maximum degree.
-/
import FracDenom.TriplingGraph

open Finset SimpleGraph
namespace FracDenom.Tripling


open Triples SixRoutes PaletteCore
open EdgeGrid (pairs)
open Doubling (Groups)
open scoped Classical
variable {n k m t d : ℕ} {V Ω : Type} {G : SimpleGraph V} {x y r : V}
variable {C Z U T e f : Finset (Fin n)} {a b z : Fin n} {J Q : Finset (Finset (Fin n))}
variable {D R M N : Finset Ω} {P : Fin n → Finset Ω} {o : Ω}
variable {u v : Bool}

def factor (n : ℕ) := Nat.choose n 3 + 168 * Nat.choose (n-3) 2

theorem indices (w : Test C) : Fintype.card (Index w.val) = Nat.choose (n-3) 2 := by
  rw [Fintype.card_coe,card_powersetCard,card_sdiff_of_subset (subset_univ _),card_univ,
    Fintype.card_fin,size w.property]

theorem cells (h : C.card = 9) : Fintype.card (Cell C) = factor n := by
  have b : Fintype.card (Block n) = Nat.choose n 3 := by
    rw [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  have t : Fintype.card (Test C) = 84 := by
    rw [Fintype.card_coe,card_powersetCard,h]; rfl
  rw [Fintype.card_sum,b,Fintype.card_sigma]
  have q (w : Test C) :
      Fintype.card (Bool × Index w.val) = 2 * Nat.choose (n-3) 2 := by
    rw [Fintype.card_prod,Fintype.card_bool,indices]
  simp only [q,sum_const,card_univ,t,smul_eq_mul,← mul_assoc]
  rfl

theorem order (h : C.card = 9) (V : Type) [Fintype V] :
    Fintype.card (Nodes C V) = factor n * Fintype.card V := by
  rw [Fintype.card_prod,cells h,mul_comm]

theorem degree [Finite V] (h : C.card = 9) (p : DegLE G d) (r : V) :
    DegLE (graph C G r) (factor n*(d+1)-1) := by
  intro x
  have hs : insert x ((graph C G r).neighborSet x) ⊆
      (insert x.1 (G.neighborSet x.1)) ×ˢ (Set.univ : Set (Cell C)) := by
    intro y hy
    refine ⟨?_,Set.mem_univ _⟩
    rcases hy with rfl | a
    · exact Set.mem_insert _ _
    exact (projects (show join G r x.1 y.1 x.2 y.2 from a)).imp Eq.symm id
  have he := Set.ncard_le_ncard hs
  rw [Set.ncard_insert_of_notMem (notMem_neighborSet_self _),Set.ncard_prod,
    Set.ncard_insert_of_notMem (notMem_neighborSet_self _),Set.ncard_univ,
    Nat.card_eq_fintype_card,cells h,mul_comm] at he
  have := he.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (p x.1) 1))
  omega

end FracDenom.Tripling
