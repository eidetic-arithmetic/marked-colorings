/-
Partitioning a finite set into prescribed sizes and accounting for their total.
-/
import FracDenom.NeighborhoodDemand

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
variable [Fintype I]

structure Pieces (R : Finset Ω) (t : I → ℕ) (F : I → Finset Ω) : Prop where
  inside : ∀ i, F i ⊆ R
  count : ∀ i, #(F i) = t i
  sep : ∀ ⦃i j⦄, i ≠ j → Disjoint (F i) (F j)

theorem pieces (R : Finset Ω) (h : ∑ i, t i ≤ #R) :
    ∃ F, Pieces R t F := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Σ i, Fin (t i)) ≤ Fintype.card R by
      simpa [Fintype.card_sigma] using h)
  let g : (Σ i, Fin (t i)) ↪ Ω := e.trans (Function.Embedding.subtype _)
  let k (i : I) : Fin (t i) ↪ Ω :=
    (⟨fun j => ⟨i,j⟩,fun x y a => by simpa using a⟩ :
      Fin (t i) ↪ (Σ j, Fin (t j))).trans g
  refine ⟨fun i => univ.map (k i),?_,fun i => by simp,?_⟩
  · intro i a ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp ha
    exact (e ⟨i,j⟩).property
  intro i j ne
  refine disjoint_left.mpr ?_
  intro a hi hj
  obtain ⟨x,_,rfl⟩ := mem_map.mp hi
  obtain ⟨y,_,hy⟩ := mem_map.mp hj
  exact ne (congrArg Sigma.fst (g.injective (a₁ := ⟨i,x⟩) (a₂ := ⟨j,y⟩) hy.symm))

variable {R : Finset Ω} {F : I → Finset Ω} [DecidableEq Ω]

theorem total (h : ∀ ⦃i j⦄, i ≠ j → Disjoint (F i) (F j)) :
    #(univ.biUnion F) = ∑ i, #(F i) :=
  card_biUnion (by intro i _ j _ ne; exact h ne)

theorem Pieces.all (p : Pieces R t F) :
    univ.biUnion F ⊆ R ∧ #(univ.biUnion F) = ∑ i, t i := by
  constructor
  · intro a h
    obtain ⟨i,_,g⟩ := mem_biUnion.mp h
    exact p.inside i g
  rw [total p.sep]
  simp only [p.count]

theorem split_inside (F : I → Finset Ω) (R : Finset Ω)
    (h : ∀ ⦃i j⦄, i ≠ j → Disjoint (F i) (F j)) :
    ∑ i, #(F i ∩ R) ≤ #R := by
  rw [← total (F := fun i => F i ∩ R) (fun _ _ k =>
    (h k).mono inter_subset_left inter_subset_left)]
  refine card_le_card ?_
  intro a ha
  obtain ⟨_,_,i⟩ := mem_biUnion.mp ha
  exact (mem_inter.mp i).2

theorem choose_sizes (l : m ≤ ∑ i, t i) :
    ∃ v : I → ℕ, (∀ i, v i ≤ t i) ∧ ∑ i, v i = m := by
  classical
  obtain ⟨F,p⟩ := pieces (t := t) (univ : Finset (Fin (∑ i, t i))) (by simp)
  obtain ⟨E,r,d⟩ := exists_subset_card_eq (l.trans_eq p.all.2.symm)
  let f (i) := F i ∩ E
  refine ⟨fun i => #(f i),fun i => (card_le_card inter_subset_left).trans_eq (p.count i),?_⟩
  rw [← total (F := f) (fun _ _ k => (p.sep k).mono inter_subset_left inter_subset_left)]
  have he : univ.biUnion f = E := by
    ext a
    constructor
    · intro h
      obtain ⟨_,_,u⟩ := mem_biUnion.mp h
      exact (mem_inter.mp u).2
    intro h
    obtain ⟨i,hi,k⟩ := mem_biUnion.mp (r h)
    exact mem_biUnion.mpr ⟨i,hi,mem_inter.mpr ⟨k,h⟩⟩
  rwa [he]

end FracDenom.Neighborhood
