/-
The list constraints on each piece, in the order of its edges.
-/
import FracDenom.AmplifierPieces

open Finset SimpleGraph
namespace FracDenom.Amplifier

open Excess Seam
variable {Ω : Type} {s d q : ℕ}

theorem start_valid (F : Fin 4 → State Ω s) :
    Valid start apart F ↔
      apart (F 2) (F 3) ∧ apart (F 0) (F 2) ∧ apart (F 0) (F 3) ∧
      apart (F 1) (F 2) ∧ apart (F 1) (F 3) := by
  constructor
  · intro h
    exact ⟨h (by decide : start.Adj 2 3),
            h (by decide : start.Adj 0 2),
            h (by decide : start.Adj 0 3),
            h (by decide : start.Adj 1 2),
            h (by decide : start.Adj 1 3)⟩
  rintro ⟨h0,h1,h2,h3,h4⟩
  apply by_edges sym
  intro e he
  simp only [startEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem single_valid (F : Fin 5 → State Ω s) :
    Valid single apart F ↔
      Reset (F 0) (F 1) (F 2) (F 3) (F 4) := by
  constructor
  · intro h
    exact ⟨h (by decide : single.Adj 1 2),
            h (by decide : single.Adj 1 4),
            h (by decide : single.Adj 2 4),
            h (by decide : single.Adj 3 4),
            h (by decide : single.Adj 3 0)⟩
  rintro ⟨h0,h1,h2,h3,h4⟩
  apply by_edges sym
  intro e he
  simp only [singleEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

set_option maxHeartbeats 600000 in
theorem short_valid (F : Fin 13 → State Ω s) :
    Valid short apart F ↔
      Step (F 0) (F 1) (F 1) (F 2) (F 3) (F 4) (F 5) (F 6) (F 7) (F 8) (F 9) ∧
      Reset (F 0) (F 2) (F 10) (F 11) (F 12) := by
  constructor
  · intro h
    exact ⟨⟨⟨h (by decide : short.Adj 3 4),
              h (by decide : short.Adj 3 5),
              h (by decide : short.Adj 4 5),
              h (by decide : short.Adj 0 4),
              h (by decide : short.Adj 1 5)⟩,
             ⟨h (by decide : short.Adj 1 6),
              h (by decide : short.Adj 1 7),
              h (by decide : short.Adj 6 7),
              h (by decide : short.Adj 2 7)⟩,
             ⟨h (by decide : short.Adj 3 8),
              h (by decide : short.Adj 3 9),
              h (by decide : short.Adj 8 9),
              h (by decide : short.Adj 6 8),
              h (by decide : short.Adj 2 9)⟩⟩,
            ⟨h (by decide : short.Adj 2 10),
             h (by decide : short.Adj 2 12),
             h (by decide : short.Adj 10 12),
             h (by decide : short.Adj 11 12),
             h (by decide : short.Adj 11 0)⟩⟩
  rintro ⟨⟨⟨h0,h1,h2,h3,h4⟩,
           ⟨h5,h6,h7,h8⟩,
           ⟨h9,h10,h11,h12,h13⟩⟩,
          ⟨h14,h15,h16,h17,h18⟩⟩
  apply by_edges sym
  intro e he
  simp only [shortEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18

set_option maxHeartbeats 600000 in
theorem branched_valid (F : Fin 20 → State Ω s) :
    Valid branched apart F ↔
      Fork (F 10) (F 11) (F 12) (F 13) (F 14) (F 15) (F 1) (F 16) ∧
      Step (F 0) (F 15) (F 16) (F 2) (F 3) (F 4) (F 5) (F 6) (F 7) (F 8) (F 9) ∧
      Reset (F 0) (F 2) (F 17) (F 18) (F 19) := by
  constructor
  · intro h
    exact ⟨⟨h (by decide : branched.Adj 10 11),
             h (by decide : branched.Adj 10 12),
             h (by decide : branched.Adj 11 12),
             h (by decide : branched.Adj 10 13),
             h (by decide : branched.Adj 10 14),
             h (by decide : branched.Adj 13 14),
             h (by decide : branched.Adj 13 15),
             h (by decide : branched.Adj 14 15),
             h (by decide : branched.Adj 11 13),
             h (by decide : branched.Adj 14 1),
             h (by decide : branched.Adj 12 1),
             h (by decide : branched.Adj 11 16),
             h (by decide : branched.Adj 12 16)⟩,
            ⟨⟨h (by decide : branched.Adj 3 4),
              h (by decide : branched.Adj 3 5),
              h (by decide : branched.Adj 4 5),
              h (by decide : branched.Adj 0 4),
              h (by decide : branched.Adj 15 5)⟩,
             ⟨h (by decide : branched.Adj 16 6),
              h (by decide : branched.Adj 16 7),
              h (by decide : branched.Adj 6 7),
              h (by decide : branched.Adj 2 7)⟩,
             ⟨h (by decide : branched.Adj 3 8),
              h (by decide : branched.Adj 3 9),
              h (by decide : branched.Adj 8 9),
              h (by decide : branched.Adj 6 8),
              h (by decide : branched.Adj 2 9)⟩⟩,
            ⟨h (by decide : branched.Adj 2 17),
             h (by decide : branched.Adj 2 19),
             h (by decide : branched.Adj 17 19),
             h (by decide : branched.Adj 18 19),
             h (by decide : branched.Adj 18 0)⟩⟩
  rintro ⟨⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩,
          ⟨⟨h13,h14,h15,h16,h17⟩,
           ⟨h18,h19,h20,h21⟩,
           ⟨h22,h23,h24,h25,h26⟩⟩,
          ⟨h27,h28,h29,h30,h31⟩⟩
  apply by_edges sym
  intro e he
  simp only [branchedEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
  · exact h19
  · exact h20
  · exact h21
  · exact h22
  · exact h23
  · exact h24
  · exact h25
  · exact h26
  · exact h27
  · exact h28
  · exact h29
  · exact h30
  · exact h31

end FracDenom.Amplifier
