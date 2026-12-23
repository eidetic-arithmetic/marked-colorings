/-
The fixed and optional edges alternate. Two extra fixed edges
put every optional endpoint outside the old vertex set.
-/
import FracDenom.ParitySwap
import FracDenom.DiagramSwitches

open SimpleGraph Finset
namespace FracDenom.Parity
open Diagram

variable {V : Type} {j : ℕ}

abbrev Vertex (V : Type) (j : ℕ) := Option (V ⊕ (Fin j × Bool))

def old (j : ℕ) : V ↪ Vertex V j :=
  ⟨fun v => some (.inl v),fun _ _ h => Sum.inl.inj (Option.some.inj h)⟩

@[simp] lemma old_apply (v : V) : old j v = some (.inl v) := rfl

def left (V : Type) (i : Fin j) : Vertex V j := some (.inr (i,false))
def right (V : Type) (i : Fin j) : Vertex V j := some (.inr (i,true))

def evenAt (x : V) : Fin (j+1) → Vertex V j := Fin.cases (old j x) (right V)
def oddAt (y : V) : Fin (j+1) → Vertex V j := Fin.lastCases (old j y) (left V)

@[simp] lemma even_zero (x : V) : evenAt x (0 : Fin (j+1)) = old j x := rfl
@[simp] lemma even_next (x : V) (i : Fin j) : evenAt x i.succ = right V i := by
  simp [evenAt]
@[simp] lemma odd_last (y : V) : oddAt y (Fin.last j) = old j y := by simp [oddAt]
@[simp] lemma odd_prev (y : V) (i : Fin j) : oddAt y i.castSucc = left V i := by
  simp [oddAt]

def fixed (x y : V) (k : Fin (j+1)) := (evenAt x k,oddAt y k)
def pairs (V : Type) (i : Fin j) := (left V i,right V i)
def spokes (x y : V) (k : Fin (j+1) × Bool) : Vertex V j × Vertex V j :=
  (none,endpoint (fixed x y) k)

def core (G : SimpleGraph V) (x y : V) (j : ℕ) :=
  G.map (old j) ⊔ links (fixed x y) univ ⊔ links (spokes x y) univ

variable {G : SimpleGraph V} {x y : V} {k l : Fin (j+1)}

theorem even_inj (x : V) : Function.Injective (evenAt (j := j) x) := by
  intro k l
  cases k using Fin.cases <;> cases l using Fin.cases <;> simp [right]

theorem odd_inj (y : V) : Function.Injective (oddAt (j := j) y) := by
  intro k l
  cases k using Fin.lastCases <;> cases l using Fin.lastCases <;> simp [left]

theorem separate (h : x ≠ y) (k l : Fin (j+1)) : evenAt x k ≠ oddAt y l := by
  cases k using Fin.cases <;> cases l using Fin.lastCases <;> simp [left,right,h]

theorem apart (h : x ≠ y) :
    Function.Injective (endpoint (fixed (j := j) x y)) := by
  rintro ⟨k,u⟩ ⟨l,v⟩ he
  cases u <;> cases v <;> simp only [endpoint,fixed,Bool.false_eq_true,↓reduceIte] at he
  · rw [even_inj _ he]
  · exact (separate h _ _ he).elim
  · exact (separate h _ _ he.symm).elim
  · rw [odd_inj _ he]

theorem pairs_inj : Function.Injective (endpoint (pairs (j := j) V)) := by
  have he (a : Fin j × Bool) : endpoint (pairs V) a = some (.inr a) := by
    rcases a with ⟨_,_|_⟩ <;> rfl
  intro a b hab
  rw [he,he] at hab
  exact Sum.inr.inj (Option.some.inj hab)

theorem old_adj (e : G.Adj x y) (a b : V) :
    (core G a b j).Adj (old j x) (old j y) :=
  Or.inl (Or.inl (map_adj_apply.mpr e))

theorem fixed_adj (h : x ≠ y) (k : Fin (j+1)) :
    (core G x y j).Adj (evenAt x k) (oddAt y k) :=
  Or.inl (Or.inr ⟨k,mem_univ _,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,separate h k k⟩⟩)

theorem hub_even (G : SimpleGraph V) (x y : V) (k : Fin (j+1)) :
    (core G x y j).Adj none (evenAt x k) := by
  refine Or.inr ⟨(k,false),mem_univ _,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,?_⟩⟩
  cases k using Fin.cases <;> simp [right]

theorem hub_odd (G : SimpleGraph V) (x y : V) (k : Fin (j+1)) :
    (core G x y j).Adj none (oddAt y k) := by
  refine Or.inr ⟨(k,true),mem_univ _,(edge_adj ..).mpr ⟨Or.inl ⟨rfl,rfl⟩,?_⟩⟩
  cases k using Fin.lastCases <;> simp [left]

theorem switches (G : SimpleGraph V) (x y : V) (j : ℕ) : Optional (core G x y j) (pairs V) := by
  refine ⟨pairs_inj,?_⟩
  intro i h
  rcases h with (e|⟨k,_,e⟩)|⟨k,_,e⟩
  · obtain ⟨a,b,_,he,-⟩ := (map_adj (old j) _ _ _).mp e
    cases he
  · have hh := ((edge_adj ..).mp e).1
    change (left V i = evenAt x k ∧ right V i = oddAt y k) ∨
      (left V i = oddAt y k ∧ right V i = evenAt x k) at hh
    rcases hh with ⟨he,-⟩|⟨he,hu⟩
    · cases k using Fin.cases <;> simp [left,right] at he
    · have hi := odd_inj y ((odd_prev y i).trans he)
      have hj := even_inj x ((even_next x i).trans hu)
      have hn := congrArg Fin.val (hi.trans hj.symm)
      simp at hn
  · rcases ((edge_adj ..).mp e).1 with ⟨he,-⟩|⟨-,he⟩ <;> cases he

end FracDenom.Parity
