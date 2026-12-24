/-
Coding the common neighborhood by its inherited two colors.
-/
import FracDenom.PlaneJumpGraphs

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}


open Neighborhood.Node

variable {W : Type}

def label (ρ : W → Fin 2) : Node (Fin 2) W → Fin 9
  | .a => 0
  | .b => 1
  | .c => 2
  | .left i => ![3,5] i
  | .right i => ![4,6] i
  | .key w => ![7,8] (ρ w)

lemma endpoints (ρ : W → Fin 2) (v : Node (Fin 2) W) :
    (label ρ v = 0 ↔ v = .a) ∧ (label ρ v = 1 ↔ v = .b) := by
  have u : ∀ i : Fin 2, (![7,8] i : Fin 9) ≠ 0 ∧ (![7,8] i : Fin 9) ≠ 1 := by decide
  cases v with
  | left i | right i => fin_cases i <;> simp [label]
  | key w => simpa [label] using u (ρ w)
  | _ => simp [label]

lemma ordinary_label (ρ : W → Fin 2) {v : Node (Fin 2) W} (h : label ρ v = 2) :
    v = c := by
  cases v with
  | left i | right i => fin_cases i <;> simp [label] at h
  | key w => exact (absurd h ((by decide : ∀ i : Fin 2, (![7,8] i : Fin 9) ≠ 2) (ρ w)))
  | c => rfl
  | _ => simp [label] at h

lemma compress {K : SimpleGraph W} (ρ : W → Fin 2) (k : ∀ x y, ¬ K.Adj x y)
    {x y : Node (Fin 2) W} (h : (graph K ρ).Adj x y) :
    wall.Adj (label ρ x) (label ρ y) := by
  cases x <;> cases y <;> simp only [Neighborhood.adj,relation,label] at h ⊢
  all_goals try exact (k _ _ h).elim
  all_goals generalize ρ _ = t at *
  all_goals revert h
  all_goals decide +revert +kernel

end FracDenom.PlaneJump
