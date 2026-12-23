/-
Order the blocks consecutively. A bandwidth bound b means there is
an injective numbering whose adjacent labels differ by at most b.
-/
import FracDenom.CircleGraph

open SimpleGraph
namespace FracDenom

def BandwidthLE {V : Type} (G : SimpleGraph V) (b : ℕ) : Prop :=
  ∃ l : V → ℕ, Function.Injective l ∧ ∀ ⦃v w⦄, G.Adj v w → l v ≤ l w + b

namespace Rings

theorem bandwidth {V : Type} {F : SimpleGraph V} {b : ℕ}
    (p k : ℕ) [NeZero p] (hb : BandwidthLE F b) :
    BandwidthLE (graph p k F) (3*p*(b+1)-1) := by
  obtain ⟨l,hl,ha⟩ := hb
  let e : Fin 3 × ZMod p ≃ Fin (3*p) := Fintype.equivFinOfCardEq
    (by rw [Fintype.card_prod,Fintype.card_fin,ZMod.card])
  let m : Vertex V p → ℕ := fun x => 3*p*l x.1 + (e x.2).val
  have h1 (x : Vertex V p) : 3*p*l x.1 ≤ m x := Nat.le_add_right _ _
  have h2 (x : Vertex V p) : m x < 3*p*(l x.1+1) := by
    rw [Nat.mul_succ]; exact Nat.add_lt_add_left (e x.2).isLt _
  refine ⟨m,?_,fun x y a => ?_⟩
  · have lt {x y : Vertex V p} (h : l x.1 < l y.1) : m x < m y :=
      (h2 _).trans_le ((Nat.mul_le_mul_left (3*p) h).trans (h1 _))
    intro x y he
    have eq : l x.1 = l y.1 := le_antisymm
      (le_of_not_gt (fun h => (lt h).ne he.symm)) (le_of_not_gt (fun h => (lt h).ne he))
    refine Prod.ext (hl eq) (e.injective (Fin.ext ?_))
    unfold m at he
    rw [eq] at he
    exact Nat.add_left_cancel he
  · have hm : l x.1 ≤ l y.1 + b := (base a).elim
      (fun h => (congrArg l h).le.trans (Nat.le_add_right _ _)) (fun h => ha h)
    have hh := (h2 x).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right hm 1))
    rw [add_assoc,mul_add] at hh
    have := h1 y
    omega

end Rings
end FracDenom
