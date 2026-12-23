/-
Testing a single line in either direction gives one side of the desired weight.
-/
import FracDenom.TwoBlockWeights

open Finset
namespace FracDenom.TwoBlock

open EdgeGrid
open scoped Classical
variable {V I : Type} {A B C D : I → V}
variable {i j k r s u v : I} {x y z a b d : V} {E : I → Finset V}
open Majority Witness
variable {Ω : Type} [Fintype I] [Fintype V] [Fintype Ω]
variable {F : I → Finset V → Finset Ω} {G : I → I → Finset Ω}
variable {t α β h : ℕ} {l : Ω → Option (V ⊕ I)} {P : V → ℕ} {R : I → ℕ}
variable {M N : Finset Ω} {T : Ω → I → Finset (Finset V)} {o o₁ o₂ : Ω} {f : Ω → I}
variable (p : Reduced t F l α β h P R M T) (g : Split A C)
include p g

def Along (U : I → Finset (Finset V)) (C : I → V) (x : V) :=
  ∃ j k, j ≠ k ∧ {x,C j} ∈ U j ∧ {x,C k} ∈ U k

def Vary (U : I → Finset (Finset V)) (A : I → V) (y : V) (r : I) :=
  ∃ i k, i ≠ k ∧ {A i,y} ∈ U r ∧ {A k,y} ∈ U r

theorem known (q : o ∉ M) (k : o ∈ square F A C i j) :
    l o = some (.inl (A i)) ∨ l o = some (.inl (C j)) ∨ l o = some (.inr j) := by
  rcases p.see (card_pair (g.gap i j)) k with ⟨x,hx,y⟩|y|⟨a,_⟩
  · simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact .inl y
    exact .inr (.inl y)
  · exact .inr (.inr y)
  exact (q a).elim

theorem at_left (i : I) (w : ∀ o ∈ M, Along (T o) C (A i) → o ∈ N) :
    echoes (square F A C i) ⊆ tags l (some (.inl (A i))) ∪ N := by
  intro o ho
  obtain ⟨j,k,n,u,v⟩ := echo_mem.mp ho
  by_cases b : o ∈ M
  · refine mem_union_right _ (w o b ⟨j,k,n,?_,?_⟩)
    · rw [p.support]
      exact mem_trace.mpr ⟨card_pair (g.gap i j),u⟩
    rw [p.support]
    exact mem_trace.mpr ⟨card_pair (g.gap i k),v⟩
  refine mem_union_left _ (mem_tags.mpr ?_)
  have := known p g b u
  have := known p g b v
  have := g.right.ne n
  grind

theorem at_right (j : I) (w : ∀ o ∈ M, Vary (T o) A (C j) j → o ∈ N) :
    echoes (fun i => square F A C i j) ⊆
      tags l (some (.inl (C j))) ∪ tags l (some (.inr j)) ∪ N := by
  intro o ho
  obtain ⟨i,k,n,u,v⟩ := echo_mem.mp ho
  by_cases b : o ∈ M
  · refine mem_union_right _ (w o b ⟨i,k,n,?_,?_⟩)
    · rw [p.support]
      exact mem_trace.mpr ⟨card_pair (g.gap i j),u⟩
    rw [p.support]
    exact mem_trace.mpr ⟨card_pair (g.gap k j),v⟩
  apply mem_union_left
  rw [mem_union,mem_tags,mem_tags]
  have := known p g b (i:=i) (j:=j) u
  have := known p g b (i:=k) (j:=j) v
  have := g.left.ne n
  grind

theorem upper (i : I) (w : ∀ o ∈ M, Along (T o) C (A i) → o ∈ N) :
    value F A C ≤ α + P (A i) + N.card := by
  have h' := (card_le_card (at_left p g i w)).trans (card_union_le _ _)
  rw [p.point] at h'
  exact (axis_low (square F A C) i).trans h'

theorem lower (j : I) (w : ∀ o ∈ M, Vary (T o) A (C j) j → o ∈ N) :
    α + h ≤ value F A C + (P (C j) + R j + N.card) := by
  have h' := (card_le_card (at_right p g j w)).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [p.point,p.line] at h'
  have b : back F A C ≤ α + P (C j) + (β + R j) + N.card :=
    (axis_low (fun j i => square F A C i j) j).trans h'
  have := complement p.array g
  have := p.cost
  omega

end FracDenom.TwoBlock
