/-
A chain with k-cliques and t terminals per block. At palette k+1, each
terminal transmits the same membership bit. Index the k links to the
next block and one old edge by distinct cells of a t-by-t square.
-/
import FracDenom.PortChain

open Finset SimpleGraph
set_option linter.unusedSectionVars false

namespace FracDenom.Square
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
variable {k t : ℕ}

abbrev Layout (k t : ℕ) := (Fin k ⊕ Unit) ↪ Fin t × Fin t

def layout (h : k < t*t) : Layout k t :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
    exact h))

variable (L : Layout k t)

def key : Fin t := (L (.inr ())).1

def row (a : Fin t) : Finset (Fin k ⊕ Unit) :=
  univ.filter fun x => (L x).1 = a

lemma row_le (a : Fin t) : (row L a).card ≤ t := by
  let f := fun x => (L x).2
  have h : Set.InjOn f ↑(row L a) := by
    intro x hx y hy he
    apply L.injective
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  rw [← Finset.card_image_of_injOn h]
  simpa using Finset.card_le_univ ((row L a).image f)

open PortChain (slots port)
local instance (v : V) : Fintype {w // G.Adj v w} := Fintype.ofFinite _
abbrev Block := Σ v : V, Fin (slots G v+1)
abbrev Vertex (k t : ℕ) := Block G × (Fin k ⊕ Fin t)

def last (v : V) : Block G := ⟨v,Fin.last _⟩
def slot (v : V) (i : Fin (slots G v)) : Block G := ⟨v,i.castSucc⟩
def incident {v w : V} (h : G.Adj v w) := slot G v (port G v ⟨w,h⟩)

def Step (i j : Block G) : Prop := i.1 = j.1 ∧ i.2.val + 1 = j.2.val

def Pair (i j : Block G) : Prop :=
  ∃ (v w : V) (h : G.Adj v w), i = incident G h ∧ j = incident G h.symm

lemma block_eq {i j : Block G} (h₁ : i.1 = j.1) (h₂ : i.2.val = j.2.val) : i = j := by
  obtain ⟨v,r⟩ := i
  obtain ⟨w,s⟩ := j
  change v = w at h₁
  subst w
  exact congrArg (Sigma.mk v) (Fin.ext h₂)

def nextBlock (i : Block G) : Block G :=
  ⟨i.1, ⟨min (i.2.val + 1) (slots G i.1),by omega⟩⟩

def prevBlock (i : Block G) : Block G := ⟨i.1, ⟨i.2.val - 1,by omega⟩⟩

variable {G} in
lemma Step.next {i j : Block G} (h : Step G i j) : nextBlock G i = j := by
  refine block_eq G h.1 ?_
  change min (i.2.val + 1) (slots G i.1) = j.2.val
  rw [h.2,congrArg (slots G) h.1]; omega

variable {G} in
lemma Step.prev {i j : Block G} (h : Step G i j) : prevBlock G j = i := by
  refine block_eq G h.1.symm ?_
  change j.2.val - 1 = i.2.val
  rw [← h.2]; omega

variable {G} in
lemma Pair.symm {i j : Block G} (h : Pair G i j) : Pair G j i := by
  obtain ⟨v,w,e,rfl,rfl⟩ := h
  exact ⟨w,v,e.symm,rfl,rfl⟩

variable {G} in
lemma Pair.adj {i j : Block G} (h : Pair G i j) : G.Adj i.1 j.1 := by
  obtain ⟨v,w,e,rfl,rfl⟩ := h
  exact e

lemma slot_inj {v : V} : Function.Injective (slot G v) := by
  intro i j he
  simpa [slot] using he

lemma pair_unique {i j l : Block G} (h : Pair G i j) (h' : Pair G i l) : j = l := by
  obtain ⟨v,w,e,rfl,rfl⟩ := h
  obtain ⟨v',w',e',he,rfl⟩ := h'
  have hv : v = v' := congrArg Sigma.fst he
  subst v'
  have hw : w = w' := congrArg Subtype.val ((port G v).injective (slot_inj G he))
  subst w'
  rfl

open Classical in
def partner (i : Block G) : Block G :=
  if h : ∃ j, Pair G i j then h.choose else i

variable {G} in
lemma Pair.partner {i j : Block G} (h : Pair G i j) : Square.partner G i = j := by
  have hx : ∃ l, Pair G i l := ⟨j,h⟩
  unfold Square.partner
  rw [dite_eq_left hx]
  exact pair_unique G hx.choose_spec h

lemma last_step (v : V) (j : Block G) : ¬ Step G (last G v) j := by
  rintro ⟨he,h⟩
  change v = j.1 at he
  change slots G v + 1 = j.2.val at h
  rw [he] at h
  omega

lemma last_pair (v : V) (j : Block G) : ¬ Pair G (last G v) j := by
  rintro ⟨u,w,h,he,rfl⟩
  have hv : v = u := congrArg Sigma.fst he
  subst u
  have e : slots G v = (port G v ⟨w,h⟩).val := congrArg (fun x : Block G => x.2.val) he
  omega

def hub (i : Block G) (c : Fin k) : Vertex G k t := (i,.inl c)
def tip (i : Block G) (a : Fin t) : Vertex G k t := (i,.inr a)
def mark (v : V) := tip (k := k) G (last G v) (key L)

def graph : SimpleGraph (Vertex G k t) where
  Adj
    | (i,.inl c), (j,.inl d) => i = j ∧ c ≠ d
    | (i,.inr a), (j,.inl c) => i = j ∨ Step G i j ∧ a = (L (.inl c)).1
    | (i,.inl c), (j,.inr a) => j = i ∨ Step G j i ∧ a = (L (.inl c)).1
    | (i,.inr a), (j,.inr b) => Pair G i j ∧ a = key L ∧ b = key L
  symm := by
    constructor
    rintro ⟨i,c|a⟩ ⟨j,d|b⟩ h
    · exact ⟨h.1.symm,Ne.symm h.2⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.2,h.2.1⟩
  loopless := by
    constructor
    rintro ⟨i,c|a⟩ h
    · exact h.2 rfl
    · exact h.1.adj.ne rfl

lemma mark_injective : Function.Injective (mark G L) := by
  intro v w he
  exact congrArg (fun x : Vertex G k t => x.1.1) he

lemma mark_independent (v w : V) : ¬ (graph G L).Adj (mark G L v) (mark G L w) :=
  fun h => last_pair G v _ h.1

lemma edge {v w : V} (h : G.Adj v w) :
    (graph G L).Adj (tip G (incident G h) (key L)) (tip G (incident G h.symm) (key L)) :=
  ⟨⟨v,w,h,rfl,rfl⟩,rfl,rfl⟩

theorem card [DecidableRel G.Adj] :
    Fintype.card (Vertex G k t) = (k+t) * (Fintype.card V + 2 * G.edgeFinset.card) := by
  have hs : ∑ v, slots G v = 2 * G.edgeFinset.card := by
    calc
      ∑ v, slots G v = ∑ v, G.degree v := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        unfold slots
        congr 1
        exact Subsingleton.elim _ _
      _ = _ := G.sum_degrees_eq_twice_card_edges
  simp only [Vertex,Block,Fintype.card_prod,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,
    Finset.sum_add_distrib,hs,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one]
  ring

end
end FracDenom.Square
