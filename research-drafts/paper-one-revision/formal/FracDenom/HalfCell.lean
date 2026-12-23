/-
Three pieces of the graph. In the cell, vertices 0,1,2,3,4,5
are A,B,C,D,E,F in that order. Vertices 6 through 9 are the
middle vertices on the short paths. The three strong joins
start at 10,14,18. In the cap, vertex 2 is the switch vertex.
-/
import FracDenom.SeamList
import FracDenom.HalfJoin

open SimpleGraph
namespace FracDenom.Halves
open Excess Seam

def openerEdges : List (Fin 6 × Fin 6) :=
  [(0,2),(2,1),(0,3),(3,1),(2,4),(4,5),(5,3)]

def opener : SimpleGraph (Fin 6) := drawing openerEdges (by decide)
instance : DecidableRel opener.Adj := by unfold opener; infer_instance

def cellEdges : List (Fin 22 × Fin 22) :=
  [(0,6),(6,2),(0,7),(7,3),(1,8),(8,2),(1,9),(9,3),(2,4),(3,4),(0,5),(1,10),(10,4),(1,11),
  (11,4),(10,12),(12,13),(13,11),(2,14),(14,5),(2,15),(15,5),(14,16),(16,17),(17,15),(3,18),
  (18,5),(3,19),(19,5),(18,20),(20,21),(21,19)]

def cell : SimpleGraph (Fin 22) := drawing cellEdges (by decide)
instance : DecidableRel cell.Adj := by unfold cell; infer_instance

def endcapEdges : List (Fin 7 × Fin 7) :=
  [(0,3),(3,2),(0,4),(4,2),(3,5),(5,6),(6,4)]

def endcap : SimpleGraph (Fin 7) := drawing endcapEdges (by decide)
instance : DecidableRel endcap.Adj := by unfold endcap; infer_instance

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] {k d : ℕ}

theorem opener_iff (hn : Fintype.card Ω = 2*k+d) (A B : State Ω k) :
    strong d A B ↔
    ∃ F : Fin 6 → State Ω k, Valid opener apart F ∧ F 0 = A ∧ F 1 = B := by
  constructor
  · intro h
    obtain ⟨P,Q,R,S,a,b,c,j,f,g,h⟩ := (long hn A B).mp h
    let T : Fin 6 → State Ω k := ![A,B,P,Q,R,S]
    refine ⟨T,by_edges sym ?_,rfl,rfl⟩
    intro e he
    simp only [openerEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact j
    · exact f
    · exact g
    · exact h
  · rintro ⟨T,hT,rfl,rfl⟩
    exact (long hn _ _).mpr ⟨T 2,T 3,T 4,T 5,
      hT (by decide : opener.Adj 0 2),
      hT (by decide : opener.Adj 2 1),
      hT (by decide : opener.Adj 0 3),
      hT (by decide : opener.Adj 3 1),
      hT (by decide : opener.Adj 2 4),
      hT (by decide : opener.Adj 4 5),
      hT (by decide : opener.Adj 5 3)⟩

theorem endcap_iff (hn : Fintype.card Ω = 2*k+d) (A B Z : State Ω k) :
    strong d A Z ↔
    ∃ F : Fin 7 → State Ω k, Valid endcap apart F ∧ F 0 = A ∧ F 1 = B ∧ F 2 = Z := by
  constructor
  · intro h
    obtain ⟨P,Q,R,S,a,b,c,j,f,g,h⟩ := (long hn A Z).mp h
    let T : Fin 7 → State Ω k := ![A,B,Z,P,Q,R,S]
    refine ⟨T,by_edges sym ?_,rfl,rfl,rfl⟩
    intro e he
    simp only [endcapEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact a
    · exact b
    · exact c
    · exact j
    · exact f
    · exact g
    · exact h
  · rintro ⟨T,hT,rfl,rfl,rfl⟩
    exact (long hn _ _).mpr ⟨T 3,T 4,T 5,T 6,
      hT (by decide : endcap.Adj 0 3),
      hT (by decide : endcap.Adj 3 2),
      hT (by decide : endcap.Adj 0 4),
      hT (by decide : endcap.Adj 4 2),
      hT (by decide : endcap.Adj 3 5),
      hT (by decide : endcap.Adj 5 6),
      hT (by decide : endcap.Adj 6 4)⟩

theorem cell_iff (hn : Fintype.card Ω = 2*k+d) (A B C D : State Ω k) :
    step d A B C D ↔
    ∃ F : Fin 22 → State Ω k, Valid cell apart F ∧ F 0 = A ∧ F 1 = B ∧ F 2 = C ∧ F 3 = D := by
  constructor
  · intro h
    obtain ⟨E,F,hg⟩ := h
    obtain ⟨I,h₁,h₂⟩ := (short hn A C).mp hg.ac
    obtain ⟨J,h₃,h₄⟩ := (short hn A D).mp hg.ad
    obtain ⟨K,h₅,h₆⟩ := (short hn B C).mp hg.bc
    obtain ⟨L,h₇,h₈⟩ := (short hn B D).mp hg.bd
    obtain ⟨P0,Q0,R0,S0,e00,e01,e02,e03,e04,e05,e06⟩ := (long hn B E).mp hg.be
    obtain ⟨P1,Q1,R1,S1,e10,e11,e12,e13,e14,e15,e16⟩ := (long hn C F).mp hg.cf
    obtain ⟨P2,Q2,R2,S2,e20,e21,e22,e23,e24,e25,e26⟩ := (long hn D F).mp hg.df
    let T : Fin 22 → State Ω k := ![A,B,C,D,E,F,I,J,K,L,P0,Q0,R0,S0,P1,Q1,R1,S1,P2,Q2,R2,S2]
    refine ⟨T,by_edges sym ?_,rfl,rfl,rfl,rfl⟩
    intro e he
    simp only [cellEdges,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
    · exact hg.ce
    · exact hg.de
    · exact hg.af
    · exact e00
    · exact e01
    · exact e02
    · exact e03
    · exact e04
    · exact e05
    · exact e06
    · exact e10
    · exact e11
    · exact e12
    · exact e13
    · exact e14
    · exact e15
    · exact e16
    · exact e20
    · exact e21
    · exact e22
    · exact e23
    · exact e24
    · exact e25
    · exact e26
  · rintro ⟨T,hT,rfl,rfl,rfl,rfl⟩
    refine ⟨T 4,T 5,?_,?_,?_,?_,hT (by decide : cell.Adj 2 4),
      hT (by decide : cell.Adj 3 4),hT (by decide : cell.Adj 0 5),?_,?_,?_⟩
    · exact (short hn _ _).mpr ⟨T 6,hT (by decide),hT (by decide)⟩
    · exact (short hn _ _).mpr ⟨T 7,hT (by decide),hT (by decide)⟩
    · exact (short hn _ _).mpr ⟨T 8,hT (by decide),hT (by decide)⟩
    · exact (short hn _ _).mpr ⟨T 9,hT (by decide),hT (by decide)⟩
    · exact (long hn _ _).mpr ⟨T 10,T 11,T 12,T 13,
        hT (by decide),hT (by decide),hT (by decide),hT (by decide),
        hT (by decide),hT (by decide),hT (by decide)⟩
    · exact (long hn _ _).mpr ⟨T 14,T 15,T 16,T 17,
        hT (by decide),hT (by decide),hT (by decide),hT (by decide),
        hT (by decide),hT (by decide),hT (by decide)⟩
    · exact (long hn _ _).mpr ⟨T 18,T 19,T 20,T 21,
        hT (by decide),hT (by decide),hT (by decide),hT (by decide),
        hT (by decide),hT (by decide),hT (by decide)⟩

end FracDenom.Halves
