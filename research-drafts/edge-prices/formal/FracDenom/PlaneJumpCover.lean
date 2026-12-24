/-
Bounding the number of occurrences of one color by a cover with cliques.
-/
import FracDenom.PlaneJumpCeilings

open Finset SimpleGraph
namespace FracDenom.PlaneJump

open Neighborhood Seam
variable {V Ω : Type} {G : SimpleGraph V} {a b : V} {s n d t q : ℕ}

variable {L : Fin (2*q+1) → V} {D : Fin (2*q+1) → Fin q}


def Cover (G : SimpleGraph V) (a b : V) (q : ℕ) (L : Fin (2*q+1) → V)
    (D : Fin (2*q+1) → Fin q) :=
  (∀ i j, i ≠ j → D i = D j → G.Adj (L i) (L j)) ∧
    ∀ x ∈ [a,b], ∀ i j, i ≠ j → ¬ G.Adj x (L i) → ¬ G.Adj x (L j) → G.Adj (L i) (L j)

instance [DecidableRel G.Adj] : Decidable (Cover G a b q L D) := by
  unfold Cover
  infer_instance

variable [DecidableEq Ω] (f : Fold G Ω s)

def hits {m : ℕ} (L : Fin m → V) (o : Ω) :=
  univ.filter fun i => o ∈ f.colors (L i)

lemma cap (h : Cover G a b q L D) (o : Ω) : #(hits f L o) ≤ q := by
  have i : Set.InjOn D ↑(hits f L o) := by
    intro x u y v e
    by_contra t
    exact Finset.disjoint_left.mp (f.separate (h.1 x y t e)) (mem_filter.mp u).2 (mem_filter.mp v).2
  simpa [card_image_of_injOn i] using card_le_univ ((hits f L o).image D)

lemma marked_cap (h : Cover G a b q L D) (o : Ω) (p : o ∈ f.colors a ∪ f.colors b) :
    #(hits f L o) ≤ 1 := by
  obtain ⟨x,u,t⟩ : ∃ x ∈ [a,b], o ∈ f.colors x := by
    rcases mem_union.mp p with v|v
    · exact ⟨a,by simp,v⟩
    exact ⟨b,by simp,v⟩
  rw [card_le_one]
  intro i g j r
  have k := (mem_filter.mp g).2
  have l := (mem_filter.mp r).2
  by_contra e
  have f1 : ¬ G.Adj x (L i) := fun a => Finset.disjoint_left.mp (f.separate a) t k
  have f2 : ¬ G.Adj x (L j) := fun a => Finset.disjoint_left.mp (f.separate a) t l
  exact Finset.disjoint_left.mp (f.separate (h.2 x u i j e f1 f2)) k l

lemma total_hits [Fintype Ω] {m : ℕ} (L : Fin m → V) : ∑ o, #(hits f L o) = m*s := by
  simp only [hits,card_filter]
  rw [sum_comm]
  simp [f.size]

end FracDenom.PlaneJump
