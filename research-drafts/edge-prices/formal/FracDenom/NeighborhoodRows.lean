/-
Splitting each row according to whether a symbol occurs at a mark or at the center.
-/
import FracDenom.NeighborhoodUpper

open Finset SimpleGraph
namespace FracDenom.Neighborhood

variable {V W I Ω : Type} {K : SimpleGraph W} {ρ : W → I} {s n m d z : ℕ} {t : I → ℕ}
open Node
variable [DecidableEq Ω] {A B C R : Finset Ω} {X Y : I → Finset Ω}
variable (f : Fold (graph K ρ) Ω s)

def topSet := f.colors a ∪ f.colors b ∪ f.colors c

def bands (i : I) := f.colors (.left i) ∪ f.colors (.right i)

def rest (i : I) := bands f i \ topSet f

def need (i : I) := s - #(rest f i)

lemma sep_bands ⦃i j : I⦄ (h : i ≠ j) :
    Disjoint (bands f i) (bands f j) := by
  simp only [bands,disjoint_union_left,disjoint_union_right]
  exact ⟨⟨f.separate h,f.separate h⟩,⟨f.separate h,f.separate h⟩⟩

lemma sep_rest ⦃i j : I⦄ (h : i ≠ j) :
    Disjoint (rest f i) (rest f j) :=
  (sep_bands f h).mono sdiff_subset sdiff_subset

lemma subset_top (i : I) (v : Ω) (h : v ∈ bands f i) (k : v ∈ topSet f) :
    v ∈ f.colors a ∪ f.colors b ∧ v ∉ f.colors c := by
  have e : Disjoint (f.colors c) (bands f i) :=
    disjoint_union_right.mpr ⟨f.separate (show (graph K ρ).Adj c (.left i) from trivial),
      f.separate (show (graph K ρ).Adj c (.right i) from trivial)⟩
  have t := disjoint_left.mp e.symm h
  exact ⟨(mem_union.mp k).resolve_right t,t⟩

lemma two_copies (i : I) : 2 * need f i ≤ #(bands f i ∩ (topSet f \ f.colors c)) := by
  let L := f.colors (.left i) ∩ topSet f
  let R := f.colors (.right i) ∩ topSet f
  have l : Disjoint L R := by
    refine disjoint_left.mpr ?_
    intro v g h
    obtain ⟨w,t⟩ := mem_inter.mp g
    have k := (subset_top f i v (mem_union_left _ w) t).1
    rcases mem_union.mp k with k|k
    · exact disjoint_left.mp (f.separate
        (show (graph K ρ).Adj a (.left i) from trivial)) k w
    exact disjoint_left.mp (f.separate (show (graph K ρ).Adj b (.right i) from trivial))
      k (mem_inter.mp h).1
  have part (v : Node I W) (z : f.colors v ⊆ bands f i) :
      need f i ≤ #(f.colors v ∩ topSet f) := by
    have k : #(f.colors v \ topSet f) ≤ #(rest f i) :=
      card_le_card (sdiff_subset_sdiff z Subset.rfl)
    have w := card_sdiff_add_card_inter (f.colors v) (topSet f)
    rw [f.size] at w
    unfold need
    omega
  have p : L ∪ R ⊆ bands f i ∩ (topSet f \ f.colors c) := by
    intro v h
    have u : v ∈ bands f i ∩ topSet f := by
      rwa [bands,union_inter_distrib_right]
    obtain ⟨j,k⟩ := mem_inter.mp u
    exact mem_inter.mpr ⟨j,mem_sdiff.mpr ⟨k,(subset_top f i v j k).2⟩⟩
  rw [two_mul]
  apply le_trans _ (card_le_card p)
  rw [card_union_of_disjoint l]
  exact Nat.add_le_add (part (.left i) subset_union_left) (part (.right i) subset_union_right)

theorem expense [Fintype I] :
    2*(∑ i, need f i) ≤ #(topSet f)-s := by
  rw [mul_sum]
  have h := split_inside (bands f) (topSet f \ f.colors c) (sep_bands f)
  rw [card_sdiff_of_subset (show f.colors c ⊆ topSet f from subset_union_right),f.size] at h
  exact (sum_le_sum (fun i _ => two_copies f i)).trans h

end FracDenom.Neighborhood
