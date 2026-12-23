/-
Closed paths and the degree conditions give two complete graphs on four letters.
-/
import FracDenom.OpenPathsClosed

open Finset
namespace FracDenom.OpenPaths

open EdgeGrid Triples
open scoped Classical
variable {V : Type} {U W T e f g S : Finset V} {A B P Q : Finset (Finset V)}
variable {a b x y u v z : V}
variable {H K L G : Finset (Finset V)}
variable {I : Type} {M : Finset I} {i j : I} {F E B' : I → Finset (Finset V)}


noncomputable def part (W : Finset V) (G : Finset (Finset V)) (x : V) :=
  insert x (W.filter (fun y => {x,y} ∈ G))

theorem in_part (p : G ⊆ pairs W) : y ∈ part W G x ↔ y = x ∨ {x,y} ∈ G := by
  simp only [part,mem_insert,mem_filter]
  exact ⟨Or.imp_right And.right,Or.imp_right fun h => ⟨(ends h p).2.1,h⟩⟩

theorem part_sub (p : G ⊆ pairs W) (h : x ∈ W) : part W G x ⊆ W := by
  intro z k
  rcases (in_part p).mp k with rfl|t
  · exact h
  exact (ends t p).2.1

theorem part_card (p : G ⊆ pairs W) (x : V) :
    (part W G x).card = freq G x + 1 := by
  let S := W.filter (fun y => {x,y} ∈ G)
  have n : x ∉ S := fun i => (ends (mem_filter.mp i).2 p).2.2 rfl
  have e : atLetter G x = rays x S := by
    ext f
    constructor
    · intro g
      obtain ⟨h,l⟩ := at_iff.mp g
      obtain ⟨z,_,rfl⟩ := second (size (p h)) l
      exact ray (mem_filter.mpr ⟨(ends h p).2.1,h⟩) x
    intro h
    obtain ⟨z,g,rfl⟩ := mem_image.mp h
    exact at_iff.mpr ⟨(mem_filter.mp g).2,by simp⟩
  exact (card_insert_of_notMem n).trans (by rw [freq,e,rays_card])

theorem Allocation.range (p : Allocation W M F E B' G) (w : W.card = 8) (h : x ∈ W) :
    3 ≤ (part W G x).card ∧ (part W G x).card ≤ 4 := by
  have := (p.exact w).1 _ h
  rw [part_card p.base]
  omega

theorem Allocation.disj (p : Allocation W M F E B' G) (w : W.card = 8)
    (n : y ∉ part W G x) : Disjoint (part W G x) (part W G y) := by
  rw [in_part p.base] at n
  refine disjoint_left.mpr fun z i j => ?_
  rcases (in_part p.base).mp i with rfl|a
  · rcases (in_part p.base).mp j with q|q
    · exact n (.inl q.symm)
    exact n (.inr (by rwa [pair_comm]))
  rcases (in_part p.base).mp j with rfl|b
  · exact n (.inr a)
  exact n (.inr (p.closed w a (by rwa [pair_comm]) (fun s => n (.inl s.symm))))

theorem Allocation.clique (p : Allocation W M F E B' G) (w : W.card = 8) (x : V) :
    pairs (part W G x) ⊆ G := by
  intro e h
  obtain ⟨a,b,n,rfl⟩ := card_eq_two.mp (size h)
  have i : a ∈ part W G x := down h (by simp)
  have j : b ∈ part W G x := down h (by simp)
  rcases (in_part p.base).mp i with rfl|u
  · exact ((in_part p.base).mp j).resolve_left n.symm
  rcases (in_part p.base).mp j with rfl|v
  · rwa [pair_comm]
  exact p.closed w (by rwa [pair_comm]) v n

theorem Allocation.two (p : Allocation W M F E B' G) (w : W.card = 8) :
    ∃ S T : Finset V, S.card = 4 ∧ T.card = 4 ∧ W = S ∪ T ∧ Disjoint S T ∧
      pairs S ⊆ G ∧ pairs T ⊆ G := by
  obtain ⟨x,h⟩ := card_pos.mp (by omega : 0 < W.card)
  obtain ⟨a,b⟩ := p.range w h
  obtain ⟨y,k,n⟩ := not_subset.mp (show ¬W ⊆ part W G x from
    fun i => by have := card_le_card i; omega)
  obtain ⟨l,r⟩ := p.range w k
  have d := p.disj w n
  have u := union_subset (part_sub p.base h) (part_sub p.base k)
  have m : W = part W G x ∪ part W G y := by
    apply (Subset.antisymm _ u)
    by_contra c
    obtain ⟨z,v,s⟩ := not_subset.mp c
    have f := (p.range w v).1
    have q := card_le_card (union_subset u (part_sub p.base v))
    have t := disjoint_union_left.mpr
      ⟨p.disj w (fun i => s (mem_union_left _ i)),p.disj w (fun i => s (mem_union_right _ i))⟩
    rw [card_union_of_disjoint t,card_union_of_disjoint d] at q
    omega
  have q := congrArg Finset.card m
  rw [card_union_of_disjoint d] at q
  exact ⟨_,_,by omega,by omega,m,d,p.clique w x,p.clique w y⟩

end FracDenom.OpenPaths
