/-
Assign every selected edge to one family, allowing coincident selections.
-/
import FracDenom.OpenPathsCharge

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


structure Cover (W : Finset V) (M : Finset I) (F : I → Finset (Finset V)) : Prop where
  wide : 7 ≤ W.card
  number : M.card = W.card-4
  full : ∀ i ∈ M, Full W (F i)
  use : ∀ ⦃e⦄, e ∈ tri W → ∃ i ∈ M, e ∈ F i

structure Allocation (W : Finset V) (M : Finset I) (F E B' : I → Finset (Finset V))
    (G : Finset (Finset V)) : Prop extends Cover W M F where
  base : G ⊆ pairs W
  pick : ∀ i ∈ M, Choice W (F i) (E i)
  sub : ∀ i ∈ M, E i ⊆ G
  own : ∀ i ∈ M, B' i ⊆ E i
  apart : ∀ ⦃i⦄, i ∈ M → ∀ ⦃j⦄, j ∈ M → i ≠ j → Disjoint (B' i) (B' j)
  all : M.biUnion B' = G

theorem Cover.assign (p : Cover W M F) : ∃ E B' G, Allocation W M F E B' G := by
  have a := p.wide
  have b := p.number
  obtain ⟨z,r⟩ := card_pos.mp (show 0 < M.card by omega)
  let : Nonempty I := ⟨z⟩
  choose! E h using fun i j => choose_pairs (p.full i j) a
  let G := M.biUnion E
  choose! f m k using fun e (i : e ∈ G) => mem_biUnion.mp i
  let B' := fun i => (E i).filter (fun e => f e = i)
  have s (i) (w : i ∈ M) : E i ⊆ G := fun _ l => mem_biUnion.mpr ⟨i,w,l⟩
  refine ⟨E,B',G,p,?_,h,s,fun _ _ => filter_subset ..,?_,?_⟩
  · intro e i
    obtain ⟨j,u,v⟩ := mem_biUnion.mp i
    exact (h j u).sub v
  · intro i _ j _ n
    exact disjoint_left.mpr fun e u v =>
      n ((mem_filter.mp u).2.symm.trans (mem_filter.mp v).2)
  apply Subset.antisymm
  · intro e i
    obtain ⟨j,l,u⟩ := mem_biUnion.mp i
    exact s j l (mem_filter.mp u).1
  intro e i
  exact mem_biUnion.mpr ⟨f e,m _ i,mem_filter.mpr ⟨k _ i,rfl⟩⟩

theorem Allocation.edges (p : Allocation W M F E B' G) :
    ∑ i ∈ M, (B' i).card = G.card := by
  have h := card_biUnion (s:=M) (t:=B') (fun _ a _ b n => p.apart a b n)
  rw [p.all] at h
  exact h.symm

theorem Allocation.edge_cap (p : Allocation W M F E B' G) (i : I) (h : i ∈ M) :
    (B' i).card ≤ 3 := (card_le_card (p.own i h)).trans (p.pick i h).cap

theorem Allocation.limit (p : Allocation W M F E B' G) : G.card ≤ M.card*3 := by
  have q := sum_le_sum p.edge_cap
  rwa [p.edges,sum_const,smul_eq_mul] at q

theorem Allocation.full_edges (p : Allocation W M F E B' G) (q : G.card = M.card*3)
    (h : i ∈ M) : (B' i).card = 3 := by
  refine (sum_eq_sum_iff_of_le p.edge_cap).mp ?_ _ h
  rw [p.edges,q,sum_const,smul_eq_mul]

theorem Allocation.edge (p : Allocation W M F E B' G) (h : i ∈ M) : B' i ⊆ G :=
  (p.own _ h).trans (p.sub _ h)

theorem Allocation.covers (p : Allocation W M F E B' G) :
    (leftOver G (tri W)).card ≤ ∑ i ∈ M, (leftOver G (F i)).card := by
  refine le_trans (card_le_card ?_) (card_biUnion_le (s:=M)
    (t:=fun i => leftOver G (F i)))
  intro e h
  obtain ⟨k,l⟩ := mem_filter.mp h
  obtain ⟨i,j,m⟩ := p.use k
  exact mem_biUnion.mpr ⟨i,j,mem_filter.mpr ⟨m,l⟩⟩

end FracDenom.OpenPaths
