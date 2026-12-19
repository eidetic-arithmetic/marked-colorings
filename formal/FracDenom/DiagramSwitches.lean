/-
The physical realization of the Boolean input. Each indexed
switch is one edge. No two switches share a vertex.
-/
import FracDenom.DiagramLinks
import FracDenom.BoardSwitches

open SimpleGraph
namespace FracDenom.Diagram

variable {J V : Type} (G : SimpleGraph V) (e : J → V × V)

def endpoint (p : J × Bool) := if p.2 then (e p.1).2 else (e p.1).1

structure Optional : Prop where
  independent : Function.Injective (endpoint e)
  absent : ∀ j, ¬ G.Adj (e j).1 (e j).2

lemma select_empty : select G e ∅ = G := by
  ext x y
  rw [select,sup_adj]
  exact or_iff_left_of_imp (by rintro ⟨j,hj,_⟩; exact (Finset.notMem_empty j hj).elim)

lemma select_insert [DecidableEq J] (T : Finset J) (j : J) :
    select G e (insert j T) = select G e T ⊔ edge (e j).1 (e j).2 := by
  ext x y
  simp only [select,sup_adj]
  change G.Adj x y ∨ (∃ i ∈ insert j T, (edge (e i).1 (e i).2).Adj x y) ↔
    (G.Adj x y ∨ ∃ i ∈ T, (edge (e i).1 (e i).2).Adj x y) ∨ _
  rw [Finset.exists_mem_insert]
  rw [or_assoc]; exact or_congr Iff.rfl or_comm

end FracDenom.Diagram
namespace FracDenom.Board.Numbering
open Tile Diagram

variable {J U : Type} (R : Numbering U)

def keySite (x : U) : R.Site := ⟨(x,R.first),by rw [R.low]; exact Nat.zero_le _⟩

def pair (c : J → U) (j : J) : R.Vertex × R.Vertex :=
  ((R.keySite (c j),H),(R.keySite (c j),V))

theorem optional (G : SimpleGraph U) {c : J → U} (hi : Function.Injective c)
    (ha : ∀ j, ¬ G.Adj (c j) R.first) :
    Optional (R.tracks.network G) (R.pair c) := by
  constructor
  · rintro ⟨i,b⟩ ⟨j,d⟩ h
    have hh := congrArg (fun x : R.Vertex => R.row x.1) h
    have hh' := congrArg Prod.snd h
    have hn : H ≠ V := by decide
    cases b <;> cases d <;> simp only [endpoint,pair,Bool.false_eq_true,↓reduceIte] at hh hh'
    · exact Prod.ext (hi hh) rfl
    · exact (hn hh').elim
    · exact (hn hh'.symm).elim
    · exact Prod.ext (hi hh) rfl
  · intro j h
    exact ha j ((R.read_edge G _).mp h)

theorem physical (G : SimpleGraph U) {c : J → U} (ha : ∀ j, c j ≠ R.first)
    (T : Finset J) :
    R.tracks.network (select G (fun j => (R.first,c j)) T) =
      select (R.tracks.network G) (R.pair c) T := by
  classical
  induction T using Finset.induction_on with
  | empty => rw [select_empty,select_empty]
  | @insert j T _ ih =>
    rw [select_insert,select_insert]
    change R.tracks.network (select G (fun j => (R.first,c j)) T ⊔ edge R.first (c j)) = _
    rw [edge_comm R.first,← ih]
    exact R.toggle _ (R.keySite (c j)) (ha j)

end FracDenom.Board.Numbering
