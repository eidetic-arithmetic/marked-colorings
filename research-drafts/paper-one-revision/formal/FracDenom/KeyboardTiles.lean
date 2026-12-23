/-
The variable increment and the terminal pair of common neighbors.
-/
import FracDenom.KeyboardTest

open Finset SimpleGraph
namespace FracDenom.Keyboard

open Amplifier Excess Seam
variable {V : Type} {G : SimpleGraph V} {a b : V} {n q r : ℕ} {H : SimpleGraph (Face n)}
    {x y u v : Face n} {Ω : Type} {s : ℕ}

def tickEdges : List (Fin 8 × Fin 8) :=
  [(1,2),(2,4),(3,4),(3,0),(1,5),(6,7),(4,6),(4,7),(5,6),(5,7)]
def tick : SimpleGraph (Fin 8) := drawing tickEdges (by decide)
instance : DecidableRel tick.Adj := by unfold tick; infer_instance

def capEdges : List (Fin 4 × Fin 4) := [(0,2),(0,3),(1,2),(1,3)]
def cap : SimpleGraph (Fin 4) := drawing capEdges (by decide)
instance : DecidableRel cap.Adj := by unfold cap; infer_instance

theorem tick_valid (F : Fin 8 → State Ω s) :
    Valid tick apart F ↔ apart (F 1) (F 2) ∧ apart (F 2) (F 4) ∧ apart (F 3) (F 4) ∧
      apart (F 3) (F 0) ∧ apart (F 1) (F 5) ∧ apart (F 6) (F 7) ∧
      apart (F 4) (F 6) ∧ apart (F 4) (F 7) ∧ apart (F 5) (F 6) ∧ apart (F 5) (F 7) := by
  constructor
  · intro h
    exact ⟨h (by decide : tick.Adj 1 2),h (by decide : tick.Adj 2 4),
      h (by decide : tick.Adj 3 4),h (by decide : tick.Adj 3 0),
      h (by decide : tick.Adj 1 5),h (by decide : tick.Adj 6 7),
      h (by decide : tick.Adj 4 6),h (by decide : tick.Adj 4 7),
      h (by decide : tick.Adj 5 6),h (by decide : tick.Adj 5 7)⟩
  rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₀⟩
  apply by_edges Excess.sym
  intro e he
  simp only [tickEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals assumption

theorem cap_valid (F : Fin 4 → State Ω s) :
    Valid cap apart F ↔ apart (F 0) (F 2) ∧ apart (F 0) (F 3) ∧
      apart (F 1) (F 2) ∧ apart (F 1) (F 3) := by
  constructor
  · intro h
    exact ⟨h (by decide : cap.Adj 0 2),h (by decide : cap.Adj 0 3),
      h (by decide : cap.Adj 1 2),h (by decide : cap.Adj 1 3)⟩
  rintro ⟨h₁,h₂,h₃,h₄⟩
  apply by_edges Excess.sym
  intro e he
  simp only [capEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl
  all_goals assumption

end FracDenom.Keyboard
