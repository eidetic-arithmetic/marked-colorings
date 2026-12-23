/-
The center and two rows for each choice of three letters.
-/
import FracDenom.PaletteCorePersist
import FracDenom.CircleTree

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

abbrev Block (n : ℕ) := ↥(tri (univ : Finset (Fin n)))
abbrev Test (C : Finset (Fin n)) := ↥(tri C)
abbrev Index (Z : Finset (Fin n)) := ↥(pairs (univ \ Z))
abbrev Row (C : Finset (Fin n)) := Σ w : Test C, Bool × Index w.val
abbrev Cell (C : Finset (Fin n)) := Block n ⊕ Row C
abbrev Nodes (C : Finset (Fin n)) (V : Type) := V × Cell C

theorem test_nonempty (w : Test C) : w.val.Nonempty :=
  card_pos.mp (by rw [size w.property]; decide)

noncomputable def key (w : Test C) := (test_nonempty w).choose

theorem key_in (w : Test C) : key w ∈ w.val := (test_nonempty w).choose_spec

def link (G : SimpleGraph V) (x y : V) (u v : Bool) : Prop :=
  match u,v with
  | false,false => G.Adj x y
  | true,false => x = y ∨ (G.Adj x y ∧ Rings.parent G x = y)
  | false,true => y = x ∨ (G.Adj y x ∧ Rings.parent G y = x)
  | true,true => False

theorem linked (h : link G x y u v) : link G y x v u := by
  cases u <;> cases v <;> first | exact h | exact (show G.Adj x y from h).symm

theorem close (h : link G x y u v) : x = y ∨ G.Adj x y := by
  cases u <;> cases v <;> simp only [link] at h
  · exact .inr h
  · exact h.imp Eq.symm fun h => h.1.symm
  · exact h.imp id And.left

def attached (r x : V) (T : Finset (Fin n)) (i : Row C) :=
  Disjoint i.2.2.val T ∧ (Disjoint i.1.val T ∨
    (x = r ∧ i.2.1 = false ∧ key i.1 ∉ T))

def join (G : SimpleGraph V) (r x y : V) : Cell C → Cell C → Prop
  | .inl A,.inl B => (x = y ∨ G.Adj x y) ∧ Disjoint A.val B.val
  | .inr i,.inl B => x = y ∧ attached r x B.val i
  | .inl A,.inr j => y = x ∧ attached r y A.val j
  | .inr i,.inr j => link G x y i.2.1 j.2.1 ∧ i.1 = j.1 ∧ Disjoint i.2.2.val j.2.2.val

theorem symmetric {i j : Cell C} (h : join G r x y i j) :
    join G r y x j i := by
  cases i <;> cases j <;> simp only [join] at *
  · exact ⟨h.1.imp Eq.symm Adj.symm,h.2.symm⟩
  · exact h
  · exact h
  exact ⟨linked h.1,h.2.1.symm,h.2.2.symm⟩

theorem projects {i j : Cell C} (h : join G r x y i j) : x = y ∨ G.Adj x y := by
  cases i <;> cases j <;> simp only [join] at h
  · exact h.1
  · exact .inl h.1.symm
  · exact .inl h.1
  exact close h.1

def graph (C : Finset (Fin n)) (G : SimpleGraph V) (r : V) : SimpleGraph (Nodes C V) where
  Adj a b := join G r a.1 b.1 a.2 b.2
  symm := ⟨fun _ _ => symmetric⟩
  loopless := by
    constructor
    rintro ⟨x,A|i⟩ h
    · change (_ ∨ _) ∧ Disjoint A.val A.val at h
      have := size A.property
      rw [disjoint_self.mp h.2,bot_eq_empty,card_empty] at this
      contradiction
    change _ ∧ _ ∧ Disjoint i.2.2.val i.2.2.val at h
    have := size i.2.2.property
    rw [disjoint_self.mp h.2.2,bot_eq_empty,card_empty] at this
    contradiction

end FracDenom.Tripling
